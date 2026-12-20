#!/usr/bin/env python3
"""Cube 3 Wi-Fi print sender.

Cross-platform (Windows, macOS, Linux) Tk application that uploads print jobs
to a Cube 3 printer over the network.

Files that already carry the `.cube3` extension are streamed unchanged. Any
other input (`.bfb`, `.stl`, G-code, ...) is encoded to Cube 3 format first,
saved to a temporary file, streamed from there, and the temporary file is
deleted once the printer reports that the CRC check passed.
"""

import json
import os
import platform
import re
import socket
import struct
import tempfile
import threading
import time
import tkinter as tk
from tkinter import filedialog, messagebox, ttk

DEFAULT_IP = "Press discover to search"
UDP_DISCOVERY_PORT = 30303
CONTROL_PORT = 30304
TELNET_PORT = 23

# Tk falls back silently if a font is missing, but picking a native UI font per
# platform keeps the layout consistent.
if platform.system() == "Windows":
    UI_FONT = "Segoe UI"
    MONO_FONT = "Consolas"
elif platform.system() == "Darwin":
    UI_FONT = "Helvetica Neue"
    MONO_FONT = "Menlo"
else:
    UI_FONT = "DejaVu Sans"
    MONO_FONT = "DejaVu Sans Mono"



# ---------------------------------------------------------------------------
# Cube 3 encoder
#
# Port of https://github.com/fritzw/cube-utils. The printer takes a `.bfb`
# payload, pads it to a whole number of 8-byte blocks (PKCS#7-style) and
# encrypts every block with Blowfish using the firmware's word order: each
# block is read and written as two LITTLE-endian 32-bit words, unlike the
# big-endian words used by the Blowfish specification.
# ---------------------------------------------------------------------------

CUBE3_KEY = b"221BBakerMycroft"
BLOCK_SIZE = 8
CUBE3_EXTENSION = ".cube3"

_MASK32 = 0xFFFFFFFF

# Blowfish initialisation tables (hexadecimal digits of pi). These mirror
# cube-utils-rs/src/constants.rs, which was generated from the reference
# blowfish.c, so the output is bit-for-bit compatible with the C tools.
P_INIT = (
    0x243F6A88, 0x85A308D3, 0x13198A2E, 0x03707344, 0xA4093822, 0x299F31D0, 0x082EFA98, 0xEC4E6C89,
    0x452821E6, 0x38D01377, 0xBE5466CF, 0x34E90C6C, 0xC0AC29B7, 0xC97C50DD, 0x3F84D5B5, 0xB5470917,
    0x9216D5D9, 0x8979FB1B,
)

S_INIT = (
    (
        0xD1310BA6, 0x98DFB5AC, 0x2FFD72DB, 0xD01ADFB7, 0xB8E1AFED, 0x6A267E96, 0xBA7C9045, 0xF12C7F99,
        0x24A19947, 0xB3916CF7, 0x0801F2E2, 0x858EFC16, 0x636920D8, 0x71574E69, 0xA458FEA3, 0xF4933D7E,
        0x0D95748F, 0x728EB658, 0x718BCD58, 0x82154AEE, 0x7B54A41D, 0xC25A59B5, 0x9C30D539, 0x2AF26013,
        0xC5D1B023, 0x286085F0, 0xCA417918, 0xB8DB38EF, 0x8E79DCB0, 0x603A180E, 0x6C9E0E8B, 0xB01E8A3E,
        0xD71577C1, 0xBD314B27, 0x78AF2FDA, 0x55605C60, 0xE65525F3, 0xAA55AB94, 0x57489862, 0x63E81440,
        0x55CA396A, 0x2AAB10B6, 0xB4CC5C34, 0x1141E8CE, 0xA15486AF, 0x7C72E993, 0xB3EE1411, 0x636FBC2A,
        0x2BA9C55D, 0x741831F6, 0xCE5C3E16, 0x9B87931E, 0xAFD6BA33, 0x6C24CF5C, 0x7A325381, 0x28958677,
        0x3B8F4898, 0x6B4BB9AF, 0xC4BFE81B, 0x66282193, 0x61D809CC, 0xFB21A991, 0x487CAC60, 0x5DEC8032,
        0xEF845D5D, 0xE98575B1, 0xDC262302, 0xEB651B88, 0x23893E81, 0xD396ACC5, 0x0F6D6FF3, 0x83F44239,
        0x2E0B4482, 0xA4842004, 0x69C8F04A, 0x9E1F9B5E, 0x21C66842, 0xF6E96C9A, 0x670C9C61, 0xABD388F0,
        0x6A51A0D2, 0xD8542F68, 0x960FA728, 0xAB5133A3, 0x6EEF0B6C, 0x137A3BE4, 0xBA3BF050, 0x7EFB2A98,
        0xA1F1651D, 0x39AF0176, 0x66CA593E, 0x82430E88, 0x8CEE8619, 0x456F9FB4, 0x7D84A5C3, 0x3B8B5EBE,
        0xE06F75D8, 0x85C12073, 0x401A449F, 0x56C16AA6, 0x4ED3AA62, 0x363F7706, 0x1BFEDF72, 0x429B023D,
        0x37D0D724, 0xD00A1248, 0xDB0FEAD3, 0x49F1C09B, 0x075372C9, 0x80991B7B, 0x25D479D8, 0xF6E8DEF7,
        0xE3FE501A, 0xB6794C3B, 0x976CE0BD, 0x04C006BA, 0xC1A94FB6, 0x409F60C4, 0x5E5C9EC2, 0x196A2463,
        0x68FB6FAF, 0x3E6C53B5, 0x1339B2EB, 0x3B52EC6F, 0x6DFC511F, 0x9B30952C, 0xCC814544, 0xAF5EBD09,
        0xBEE3D004, 0xDE334AFD, 0x660F2807, 0x192E4BB3, 0xC0CBA857, 0x45C8740F, 0xD20B5F39, 0xB9D3FBDB,
        0x5579C0BD, 0x1A60320A, 0xD6A100C6, 0x402C7279, 0x679F25FE, 0xFB1FA3CC, 0x8EA5E9F8, 0xDB3222F8,
        0x3C7516DF, 0xFD616B15, 0x2F501EC8, 0xAD0552AB, 0x323DB5FA, 0xFD238760, 0x53317B48, 0x3E00DF82,
        0x9E5C57BB, 0xCA6F8CA0, 0x1A87562E, 0xDF1769DB, 0xD542A8F6, 0x287EFFC3, 0xAC6732C6, 0x8C4F5573,
        0x695B27B0, 0xBBCA58C8, 0xE1FFA35D, 0xB8F011A0, 0x10FA3D98, 0xFD2183B8, 0x4AFCB56C, 0x2DD1D35B,
        0x9A53E479, 0xB6F84565, 0xD28E49BC, 0x4BFB9790, 0xE1DDF2DA, 0xA4CB7E33, 0x62FB1341, 0xCEE4C6E8,
        0xEF20CADA, 0x36774C01, 0xD07E9EFE, 0x2BF11FB4, 0x95DBDA4D, 0xAE909198, 0xEAAD8E71, 0x6B93D5A0,
        0xD08ED1D0, 0xAFC725E0, 0x8E3C5B2F, 0x8E7594B7, 0x8FF6E2FB, 0xF2122B64, 0x8888B812, 0x900DF01C,
        0x4FAD5EA0, 0x688FC31C, 0xD1CFF191, 0xB3A8C1AD, 0x2F2F2218, 0xBE0E1777, 0xEA752DFE, 0x8B021FA1,
        0xE5A0CC0F, 0xB56F74E8, 0x18ACF3D6, 0xCE89E299, 0xB4A84FE0, 0xFD13E0B7, 0x7CC43B81, 0xD2ADA8D9,
        0x165FA266, 0x80957705, 0x93CC7314, 0x211A1477, 0xE6AD2065, 0x77B5FA86, 0xC75442F5, 0xFB9D35CF,
        0xEBCDAF0C, 0x7B3E89A0, 0xD6411BD3, 0xAE1E7E49, 0x00250E2D, 0x2071B35E, 0x226800BB, 0x57B8E0AF,
        0x2464369B, 0xF009B91E, 0x5563911D, 0x59DFA6AA, 0x78C14389, 0xD95A537F, 0x207D5BA2, 0x02E5B9C5,
        0x83260376, 0x6295CFA9, 0x11C81968, 0x4E734A41, 0xB3472DCA, 0x7B14A94A, 0x1B510052, 0x9A532915,
        0xD60F573F, 0xBC9BC6E4, 0x2B60A476, 0x81E67400, 0x08BA6FB5, 0x571BE91F, 0xF296EC6B, 0x2A0DD915,
        0xB6636521, 0xE7B9F9B6, 0xFF34052E, 0xC5855664, 0x53B02D5D, 0xA99F8FA1, 0x08BA4799, 0x6E85076A,
    ),
    (
        0x4B7A70E9, 0xB5B32944, 0xDB75092E, 0xC4192623, 0xAD6EA6B0, 0x49A7DF7D, 0x9CEE60B8, 0x8FEDB266,
        0xECAA8C71, 0x699A17FF, 0x5664526C, 0xC2B19EE1, 0x193602A5, 0x75094C29, 0xA0591340, 0xE4183A3E,
        0x3F54989A, 0x5B429D65, 0x6B8FE4D6, 0x99F73FD6, 0xA1D29C07, 0xEFE830F5, 0x4D2D38E6, 0xF0255DC1,
        0x4CDD2086, 0x8470EB26, 0x6382E9C6, 0x021ECC5E, 0x09686B3F, 0x3EBAEFC9, 0x3C971814, 0x6B6A70A1,
        0x687F3584, 0x52A0E286, 0xB79C5305, 0xAA500737, 0x3E07841C, 0x7FDEAE5C, 0x8E7D44EC, 0x5716F2B8,
        0xB03ADA37, 0xF0500C0D, 0xF01C1F04, 0x0200B3FF, 0xAE0CF51A, 0x3CB574B2, 0x25837A58, 0xDC0921BD,
        0xD19113F9, 0x7CA92FF6, 0x94324773, 0x22F54701, 0x3AE5E581, 0x37C2DADC, 0xC8B57634, 0x9AF3DDA7,
        0xA9446146, 0x0FD0030E, 0xECC8C73E, 0xA4751E41, 0xE238CD99, 0x3BEA0E2F, 0x3280BBA1, 0x183EB331,
        0x4E548B38, 0x4F6DB908, 0x6F420D03, 0xF60A04BF, 0x2CB81290, 0x24977C79, 0x5679B072, 0xBCAF89AF,
        0xDE9A771F, 0xD9930810, 0xB38BAE12, 0xDCCF3F2E, 0x5512721F, 0x2E6B7124, 0x501ADDE6, 0x9F84CD87,
        0x7A584718, 0x7408DA17, 0xBC9F9ABC, 0xE94B7D8C, 0xEC7AEC3A, 0xDB851DFA, 0x63094366, 0xC464C3D2,
        0xEF1C1847, 0x3215D908, 0xDD433B37, 0x24C2BA16, 0x12A14D43, 0x2A65C451, 0x50940002, 0x133AE4DD,
        0x71DFF89E, 0x10314E55, 0x81AC77D6, 0x5F11199B, 0x043556F1, 0xD7A3C76B, 0x3C11183B, 0x5924A509,
        0xF28FE6ED, 0x97F1FBFA, 0x9EBABF2C, 0x1E153C6E, 0x86E34570, 0xEAE96FB1, 0x860E5E0A, 0x5A3E2AB3,
        0x771FE71C, 0x4E3D06FA, 0x2965DCB9, 0x99E71D0F, 0x803E89D6, 0x5266C825, 0x2E4CC978, 0x9C10B36A,
        0xC6150EBA, 0x94E2EA78, 0xA5FC3C53, 0x1E0A2DF4, 0xF2F74EA7, 0x361D2B3D, 0x1939260F, 0x19C27960,
        0x5223A708, 0xF71312B6, 0xEBADFE6E, 0xEAC31F66, 0xE3BC4595, 0xA67BC883, 0xB17F37D1, 0x018CFF28,
        0xC332DDEF, 0xBE6C5AA5, 0x65582185, 0x68AB9802, 0xEECEA50F, 0xDB2F953B, 0x2AEF7DAD, 0x5B6E2F84,
        0x1521B628, 0x29076170, 0xECDD4775, 0x619F1510, 0x13CCA830, 0xEB61BD96, 0x0334FE1E, 0xAA0363CF,
        0xB5735C90, 0x4C70A239, 0xD59E9E0B, 0xCBAADE14, 0xEECC86BC, 0x60622CA7, 0x9CAB5CAB, 0xB2F3846E,
        0x648B1EAF, 0x19BDF0CA, 0xA02369B9, 0x655ABB50, 0x40685A32, 0x3C2AB4B3, 0x319EE9D5, 0xC021B8F7,
        0x9B540B19, 0x875FA099, 0x95F7997E, 0x623D7DA8, 0xF837889A, 0x97E32D77, 0x11ED935F, 0x16681281,
        0x0E358829, 0xC7E61FD6, 0x96DEDFA1, 0x7858BA99, 0x57F584A5, 0x1B227263, 0x9B83C3FF, 0x1AC24696,
        0xCDB30AEB, 0x532E3054, 0x8FD948E4, 0x6DBC3128, 0x58EBF2EF, 0x34C6FFEA, 0xFE28ED61, 0xEE7C3C73,
        0x5D4A14D9, 0xE864B7E3, 0x42105D14, 0x203E13E0, 0x45EEE2B6, 0xA3AAABEA, 0xDB6C4F15, 0xFACB4FD0,
        0xC742F442, 0xEF6ABBB5, 0x654F3B1D, 0x41CD2105, 0xD81E799E, 0x86854DC7, 0xE44B476A, 0x3D816250,
        0xCF62A1F2, 0x5B8D2646, 0xFC8883A0, 0xC1C7B6A3, 0x7F1524C3, 0x69CB7492, 0x47848A0B, 0x5692B285,
        0x095BBF00, 0xAD19489D, 0x1462B174, 0x23820E00, 0x58428D2A, 0x0C55F5EA, 0x1DADF43E, 0x233F7061,
        0x3372F092, 0x8D937E41, 0xD65FECF1, 0x6C223BDB, 0x7CDE3759, 0xCBEE7460, 0x4085F2A7, 0xCE77326E,
        0xA6078084, 0x19F8509E, 0xE8EFD855, 0x61D99735, 0xA969A7AA, 0xC50C06C2, 0x5A04ABFC, 0x800BCADC,
        0x9E447A2E, 0xC3453484, 0xFDD56705, 0x0E1E9EC9, 0xDB73DBD3, 0x105588CD, 0x675FDA79, 0xE3674340,
        0xC5C43465, 0x713E38D8, 0x3D28F89E, 0xF16DFF20, 0x153E21E7, 0x8FB03D4A, 0xE6E39F2B, 0xDB83ADF7,
    ),
    (
        0xE93D5A68, 0x948140F7, 0xF64C261C, 0x94692934, 0x411520F7, 0x7602D4F7, 0xBCF46B2E, 0xD4A20068,
        0xD4082471, 0x3320F46A, 0x43B7D4B7, 0x500061AF, 0x1E39F62E, 0x97244546, 0x14214F74, 0xBF8B8840,
        0x4D95FC1D, 0x96B591AF, 0x70F4DDD3, 0x66A02F45, 0xBFBC09EC, 0x03BD9785, 0x7FAC6DD0, 0x31CB8504,
        0x96EB27B3, 0x55FD3941, 0xDA2547E6, 0xABCA0A9A, 0x28507825, 0x530429F4, 0x0A2C86DA, 0xE9B66DFB,
        0x68DC1462, 0xD7486900, 0x680EC0A4, 0x27A18DEE, 0x4F3FFEA2, 0xE887AD8C, 0xB58CE006, 0x7AF4D6B6,
        0xAACE1E7C, 0xD3375FEC, 0xCE78A399, 0x406B2A42, 0x20FE9E35, 0xD9F385B9, 0xEE39D7AB, 0x3B124E8B,
        0x1DC9FAF7, 0x4B6D1856, 0x26A36631, 0xEAE397B2, 0x3A6EFA74, 0xDD5B4332, 0x6841E7F7, 0xCA7820FB,
        0xFB0AF54E, 0xD8FEB397, 0x454056AC, 0xBA489527, 0x55533A3A, 0x20838D87, 0xFE6BA9B7, 0xD096954B,
        0x55A867BC, 0xA1159A58, 0xCCA92963, 0x99E1DB33, 0xA62A4A56, 0x3F3125F9, 0x5EF47E1C, 0x9029317C,
        0xFDF8E802, 0x04272F70, 0x80BB155C, 0x05282CE3, 0x95C11548, 0xE4C66D22, 0x48C1133F, 0xC70F86DC,
        0x07F9C9EE, 0x41041F0F, 0x404779A4, 0x5D886E17, 0x325F51EB, 0xD59BC0D1, 0xF2BCC18F, 0x41113564,
        0x257B7834, 0x602A9C60, 0xDFF8E8A3, 0x1F636C1B, 0x0E12B4C2, 0x02E1329E, 0xAF664FD1, 0xCAD18115,
        0x6B2395E0, 0x333E92E1, 0x3B240B62, 0xEEBEB922, 0x85B2A20E, 0xE6BA0D99, 0xDE720C8C, 0x2DA2F728,
        0xD0127845, 0x95B794FD, 0x647D0862, 0xE7CCF5F0, 0x5449A36F, 0x877D48FA, 0xC39DFD27, 0xF33E8D1E,
        0x0A476341, 0x992EFF74, 0x3A6F6EAB, 0xF4F8FD37, 0xA812DC60, 0xA1EBDDF8, 0x991BE14C, 0xDB6E6B0D,
        0xC67B5510, 0x6D672C37, 0x2765D43B, 0xDCD0E804, 0xF1290DC7, 0xCC00FFA3, 0xB5390F92, 0x690FED0B,
        0x667B9FFB, 0xCEDB7D9C, 0xA091CF0B, 0xD9155EA3, 0xBB132F88, 0x515BAD24, 0x7B9479BF, 0x763BD6EB,
        0x37392EB3, 0xCC115979, 0x8026E297, 0xF42E312D, 0x6842ADA7, 0xC66A2B3B, 0x12754CCC, 0x782EF11C,
        0x6A124237, 0xB79251E7, 0x06A1BBE6, 0x4BFB6350, 0x1A6B1018, 0x11CAEDFA, 0x3D25BDD8, 0xE2E1C3C9,
        0x44421659, 0x0A121386, 0xD90CEC6E, 0xD5ABEA2A, 0x64AF674E, 0xDA86A85F, 0xBEBFE988, 0x64E4C3FE,
        0x9DBC8057, 0xF0F7C086, 0x60787BF8, 0x6003604D, 0xD1FD8346, 0xF6381FB0, 0x7745AE04, 0xD736FCCC,
        0x83426B33, 0xF01EAB71, 0xB0804187, 0x3C005E5F, 0x77A057BE, 0xBDE8AE24, 0x55464299, 0xBF582E61,
        0x4E58F48F, 0xF2DDFDA2, 0xF474EF38, 0x8789BDC2, 0x5366F9C3, 0xC8B38E74, 0xB475F255, 0x46FCD9B9,
        0x7AEB2661, 0x8B1DDF84, 0x846A0E79, 0x915F95E2, 0x466E598E, 0x20B45770, 0x8CD55591, 0xC902DE4C,
        0xB90BACE1, 0xBB8205D0, 0x11A86248, 0x7574A99E, 0xB77F19B6, 0xE0A9DC09, 0x662D09A1, 0xC4324633,
        0xE85A1F02, 0x09F0BE8C, 0x4A99A025, 0x1D6EFE10, 0x1AB93D1D, 0x0BA5A4DF, 0xA186F20F, 0x2868F169,
        0xDCB7DA83, 0x573906FE, 0xA1E2CE9B, 0x4FCD7F52, 0x50115E01, 0xA70683FA, 0xA002B5C4, 0x0DE6D027,
        0x9AF88C27, 0x773F8641, 0xC3604C06, 0x61A806B5, 0xF0177A28, 0xC0F586E0, 0x006058AA, 0x30DC7D62,
        0x11E69ED7, 0x2338EA63, 0x53C2DD94, 0xC2C21634, 0xBBCBEE56, 0x90BCB6DE, 0xEBFC7DA1, 0xCE591D76,
        0x6F05E409, 0x4B7C0188, 0x39720A3D, 0x7C927C24, 0x86E3725F, 0x724D9DB9, 0x1AC15BB4, 0xD39EB8FC,
        0xED545578, 0x08FCA5B5, 0xD83D7CD3, 0x4DAD0FC4, 0x1E50EF5E, 0xB161E6F8, 0xA28514D9, 0x6C51133C,
        0x6FD5C7E7, 0x56E14EC4, 0x362ABFCE, 0xDDC6C837, 0xD79A3234, 0x92638212, 0x670EFA8E, 0x406000E0,
    ),
    (
        0x3A39CE37, 0xD3FAF5CF, 0xABC27737, 0x5AC52D1B, 0x5CB0679E, 0x4FA33742, 0xD3822740, 0x99BC9BBE,
        0xD5118E9D, 0xBF0F7315, 0xD62D1C7E, 0xC700C47B, 0xB78C1B6B, 0x21A19045, 0xB26EB1BE, 0x6A366EB4,
        0x5748AB2F, 0xBC946E79, 0xC6A376D2, 0x6549C2C8, 0x530FF8EE, 0x468DDE7D, 0xD5730A1D, 0x4CD04DC6,
        0x2939BBDB, 0xA9BA4650, 0xAC9526E8, 0xBE5EE304, 0xA1FAD5F0, 0x6A2D519A, 0x63EF8CE2, 0x9A86EE22,
        0xC089C2B8, 0x43242EF6, 0xA51E03AA, 0x9CF2D0A4, 0x83C061BA, 0x9BE96A4D, 0x8FE51550, 0xBA645BD6,
        0x2826A2F9, 0xA73A3AE1, 0x4BA99586, 0xEF5562E9, 0xC72FEFD3, 0xF752F7DA, 0x3F046F69, 0x77FA0A59,
        0x80E4A915, 0x87B08601, 0x9B09E6AD, 0x3B3EE593, 0xE990FD5A, 0x9E34D797, 0x2CF0B7D9, 0x022B8B51,
        0x96D5AC3A, 0x017DA67D, 0xD1CF3ED6, 0x7C7D2D28, 0x1F9F25CF, 0xADF2B89B, 0x5AD6B472, 0x5A88F54C,
        0xE029AC71, 0xE019A5E6, 0x47B0ACFD, 0xED93FA9B, 0xE8D3C48D, 0x283B57CC, 0xF8D56629, 0x79132E28,
        0x785F0191, 0xED756055, 0xF7960E44, 0xE3D35E8C, 0x15056DD4, 0x88F46DBA, 0x03A16125, 0x0564F0BD,
        0xC3EB9E15, 0x3C9057A2, 0x97271AEC, 0xA93A072A, 0x1B3F6D9B, 0x1E6321F5, 0xF59C66FB, 0x26DCF319,
        0x7533D928, 0xB155FDF5, 0x03563482, 0x8ABA3CBB, 0x28517711, 0xC20AD9F8, 0xABCC5167, 0xCCAD925F,
        0x4DE81751, 0x3830DC8E, 0x379D5862, 0x9320F991, 0xEA7A90C2, 0xFB3E7BCE, 0x5121CE64, 0x774FBE32,
        0xA8B6E37E, 0xC3293D46, 0x48DE5369, 0x6413E680, 0xA2AE0810, 0xDD6DB224, 0x69852DFD, 0x09072166,
        0xB39A460A, 0x6445C0DD, 0x586CDECF, 0x1C20C8AE, 0x5BBEF7DD, 0x1B588D40, 0xCCD2017F, 0x6BB4E3BB,
        0xDDA26A7E, 0x3A59FF45, 0x3E350A44, 0xBCB4CDD5, 0x72EACEA8, 0xFA6484BB, 0x8D6612AE, 0xBF3C6F47,
        0xD29BE463, 0x542F5D9E, 0xAEC2771B, 0xF64E6370, 0x740E0D8D, 0xE75B1357, 0xF8721671, 0xAF537D5D,
        0x4040CB08, 0x4EB4E2CC, 0x34D2466A, 0x0115AF84, 0xE1B00428, 0x95983A1D, 0x06B89FB4, 0xCE6EA048,
        0x6F3F3B82, 0x3520AB82, 0x011A1D4B, 0x277227F8, 0x611560B1, 0xE7933FDC, 0xBB3A792B, 0x344525BD,
        0xA08839E1, 0x51CE794B, 0x2F32C9B7, 0xA01FBAC9, 0xE01CC87E, 0xBCC7D1F6, 0xCF0111C3, 0xA1E8AAC7,
        0x1A908749, 0xD44FBD9A, 0xD0DADECB, 0xD50ADA38, 0x0339C32A, 0xC6913667, 0x8DF9317C, 0xE0B12B4F,
        0xF79E59B7, 0x43F5BB3A, 0xF2D519FF, 0x27D9459C, 0xBF97222C, 0x15E6FC2A, 0x0F91FC71, 0x9B941525,
        0xFAE59361, 0xCEB69CEB, 0xC2A86459, 0x12BAA8D1, 0xB6C1075E, 0xE3056A0C, 0x10D25065, 0xCB03A442,
        0xE0EC6E0E, 0x1698DB3B, 0x4C98A0BE, 0x3278E964, 0x9F1F9532, 0xE0D392DF, 0xD3A0342B, 0x8971F21E,
        0x1B0A7441, 0x4BA3348C, 0xC5BE7120, 0xC37632D8, 0xDF359F8D, 0x9B992F2E, 0xE60B6F47, 0x0FE3F11D,
        0xE54CDA54, 0x1EDAD891, 0xCE6279CF, 0xCD3E7E6F, 0x1618B166, 0xFD2C1D05, 0x848FD2C5, 0xF6FB2299,
        0xF523F357, 0xA6327623, 0x93A83531, 0x56CCCD02, 0xACF08162, 0x5A75EBB5, 0x6E163697, 0x88D273CC,
        0xDE966292, 0x81B949D0, 0x4C50901B, 0x71C65614, 0xE6C6C7BD, 0x327A140A, 0x45E1D006, 0xC3F27B9A,
        0xC9AA53FD, 0x62A80F00, 0xBB25BFE2, 0x35BDD2F6, 0x71126905, 0xB2040222, 0xB6CBCF7C, 0xCD769C2B,
        0x53113EC0, 0x1640E3D3, 0x38ABBD60, 0x2547ADF0, 0xBA38209C, 0xF746CE76, 0x77AFA1C5, 0x20756060,
        0x85CBFE4E, 0x8AE88DD8, 0x7AAAF9B0, 0x4CF9AA7E, 0x1948C25C, 0x02FB8A8C, 0x01C36AE4, 0xD6EBE1F9,
        0x90D4F869, 0xA65CDEA0, 0x3F09252D, 0xC208E69F, 0xB74E6132, 0xCE77E25B, 0x578FDFE3, 0x3AC372E6,
    ),
)

_UNPACK_LE = struct.Struct("<II").unpack_from
_PACK_LE = struct.Struct("<II").pack_into


class BlowfishKey:
    """Expanded Blowfish key (P-array plus four S-boxes)."""

    __slots__ = ("p", "s")

    def __init__(self, key):
        if not key:
            raise ValueError("Blowfish key must not be empty")

        p = list(P_INIT)
        s = [list(box) for box in S_INIT]

        # XOR the P-array with the key bytes, cycling through the key.
        key_len = len(key)
        j = 0
        for i in range(18):
            word = 0
            for _ in range(4):
                word = (word << 8) | key[j % key_len]
                j += 1
            p[i] ^= word

        self.p = p
        self.s = s

        # Recompute the P-array, then all four S-boxes, in place.
        left = right = 0
        for i in range(0, 18, 2):
            left, right = self._encrypt_words(left, right)
            p[i] = left
            p[i + 1] = right

        for box in s:
            for i in range(0, 256, 2):
                left, right = self._encrypt_words(left, right)
                box[i] = left
                box[i + 1] = right

    def _encrypt_words(self, left, right):
        p = self.p
        s0, s1, s2, s3 = self.s

        # 15 rounds with a swap, then a final round without one.
        for i in range(15):
            left ^= p[i]
            h = s0[left >> 24] + s1[(left >> 16) & 0xFF]
            h &= _MASK32
            h ^= s2[(left >> 8) & 0xFF]
            h = (h + s3[left & 0xFF]) & _MASK32
            right ^= h
            left, right = right, left

        left ^= p[15]
        h = s0[left >> 24] + s1[(left >> 16) & 0xFF]
        h &= _MASK32
        h ^= s2[(left >> 8) & 0xFF]
        h = (h + s3[left & 0xFF]) & _MASK32
        right ^= h
        right ^= p[16]
        left ^= p[17]
        return left & _MASK32, right & _MASK32

    def encrypt(self, buffer, progress=None):
        """Encrypt every 8-byte block of ``buffer`` (a bytearray) in place."""
        if len(buffer) % BLOCK_SIZE:
            raise ValueError("buffer length must be a multiple of 8")

        p = self.p
        s0, s1, s2, s3 = self.s
        unpack = _UNPACK_LE
        pack = _PACK_LE
        total = len(buffer)
        step = 32768 * BLOCK_SIZE  # 256 KiB between progress callbacks

        for chunk_start in range(0, total, step):
            chunk_end = min(chunk_start + step, total)
            for offset in range(chunk_start, chunk_end, BLOCK_SIZE):
                left, right = unpack(buffer, offset)

                for i in range(15):
                    left ^= p[i]
                    h = s0[left >> 24] + s1[(left >> 16) & 0xFF]
                    h &= _MASK32
                    h ^= s2[(left >> 8) & 0xFF]
                    h = (h + s3[left & 0xFF]) & _MASK32
                    right ^= h
                    left, right = right, left

                left ^= p[15]
                h = s0[left >> 24] + s1[(left >> 16) & 0xFF]
                h &= _MASK32
                h ^= s2[(left >> 8) & 0xFF]
                h = (h + s3[left & 0xFF]) & _MASK32
                right ^= h
                right ^= p[16]
                left ^= p[17]

                pack(buffer, offset, left & _MASK32, right & _MASK32)

            if progress is not None:
                progress(chunk_end / total)


_KEY_CACHE = None


def _cube3_key():
    global _KEY_CACHE
    if _KEY_CACHE is None:
        _KEY_CACHE = BlowfishKey(CUBE3_KEY)
    return _KEY_CACHE


def encode_cube3(data, progress=None):
    """Pad and encrypt a `.bfb` payload, returning `.cube3` bytes.

    ``progress`` is called with a fraction between 0 and 1 while the data is
    encrypted, which keeps a GUI responsive and gives the user feedback.
    """
    padded_len = (len(data) + BLOCK_SIZE) // BLOCK_SIZE * BLOCK_SIZE
    pad = padded_len - len(data)

    buffer = bytearray(data)
    buffer.extend(bytes((pad,)) * pad)

    _cube3_key().encrypt(buffer, progress=progress)
    return bytes(buffer)


def prepare_print_file(filepath, progress=None):
    """Return ``(name_to_send, cube3_bytes, temporary_path)`` for an upload.

    Files that already end in ``.cube3`` are passed through untouched and
    ``temporary_path`` is ``None``. Anything else (STL, G-code, ``.bfb``, ...)
    is encoded to Cube 3 format, written to a temporary file, and read back so
    the caller streams exactly the bytes that were saved. The caller owns
    ``temporary_path`` and must remove it once the printer's CRC check passes.
    """
    name = os.path.basename(filepath)
    with open(filepath, "rb") as handle:
        data = handle.read()

    if name.lower().endswith(CUBE3_EXTENSION):
        return name, data, None

    encoded = encode_cube3(data, progress=progress)
    target_name = os.path.splitext(name)[0] + CUBE3_EXTENSION

    descriptor, temporary_path = tempfile.mkstemp(
        prefix="cube3-", suffix=CUBE3_EXTENSION
    )
    try:
        with os.fdopen(descriptor, "wb") as handle:
            handle.write(encoded)
        # Read the file back rather than trusting the in-memory copy: the
        # upload must come from the temporary file we just wrote.
        with open(temporary_path, "rb") as handle:
            encoded = handle.read()
    except BaseException:
        remove_temporary_file(temporary_path)
        raise

    return target_name, encoded, temporary_path


def remove_temporary_file(path):
    """Delete ``path`` if it exists, ignoring races and double deletes."""
    if not path:
        return
    try:
        os.unlink(path)
    except FileNotFoundError:
        pass
    except OSError:
        # Windows keeps a handle briefly after close; retry once.
        try:
            time.sleep(0.2)
            os.unlink(path)
        except OSError:
            pass


def strip_telnet_iac(data):
    """Remove Telnet IAC negotiation sequences from raw bytes."""
    out = bytearray()
    i = 0
    n = len(data)
    while i < n:
        b = data[i]
        if b == 0xFF and i + 1 < n:
            cmd = data[i + 1]
            if cmd == 0xFF:  # escaped literal 0xFF
                out.append(0xFF)
                i += 2
            elif cmd in (251, 252, 253, 254):  # WILL / WONT / DO / DONT + option
                i += 3
            elif cmd == 250:  # subnegotiation: skip to IAC SE
                end = data.find(b"\xff\xf0", i + 2)
                i = n if end == -1 else end + 2
            else:
                i += 2
        else:
            out.append(b)
            i += 1
    return bytes(out)


def recv_json(sock):
    buf = b""
    while True:
        chunk = sock.recv(4096)
        if not chunk:
            break
        buf += chunk
        if b"\x00" in buf:
            break
    messages = []
    for raw in buf.split(b"\x00"):
        raw = raw.strip()
        if raw.startswith(b"{"):
            try:
                messages.append(json.loads(raw.decode("utf-8", errors="ignore")))
            except json.JSONDecodeError:
                pass
    return messages


def send_json(sock, obj):
    payload = json.dumps(obj, separators=(",", ":")).encode("utf-8") + b"\x00"
    sock.sendall(payload)


# ---------------------------------------------------------------------------
# Printer light control (ported from cube3_light.py)
#
# msg_method 21 toggles the printer light and replies with
# {"payload": {"lights_on": true/false}}. Firmware may ignore the requested
# state, so the reply is checked and one retry is sent if it did not match.
# ---------------------------------------------------------------------------

LIGHT_METHOD = 21


def extract_lights_on(messages):
    for r in messages:
        payload = r.get("payload", {})
        if isinstance(payload, dict) and "lights_on" in payload:
            return bool(payload["lights_on"])
    return None


class PrinterPickerDialog(tk.Toplevel):
    def __init__(self, parent, printers, on_select):
        super().__init__(parent)
        self.title("Discovered Cube 3 Printers")
        self.geometry("440x230")
        self.resizable(False, False)
        self.transient(parent)
        self.grab_set()
        self.on_select = on_select

        ttk.Label(self, text="Select a printer on your network:", font=(UI_FONT, 9, "bold")).pack(
            anchor="w", padx=12, pady=(10, 6)
        )

        cols = ("name", "ip", "status")
        self.tree = ttk.Treeview(self, columns=cols, show="headings", height=5)
        self.tree.heading("name", text="Printer Name")
        self.tree.heading("ip", text="IP Address")
        self.tree.heading("status", text="Status")
        self.tree.column("name", width=150)
        self.tree.column("ip", width=130)
        self.tree.column("status", width=120)
        self.tree.pack(fill="both", expand=True, padx=12)

        for info in printers:
            self.tree.insert("", "end", values=(info["name"], info["ip"], info["status"]))

        first = self.tree.get_children()
        if first:
            self.tree.selection_set(first[0])
        self.tree.bind("<Double-1>", lambda e: self._choose())

        btn_row = ttk.Frame(self)
        btn_row.pack(fill="x", padx=12, pady=10)
        ttk.Button(btn_row, text="Select Printer", command=self._choose).pack(side="right", padx=(6, 0))
        ttk.Button(btn_row, text="Cancel", command=self.destroy).pack(side="right")

    def _choose(self):
        sel = self.tree.selection()
        if sel:
            vals = self.tree.item(sel[0], "values")
            self.on_select(vals[0], vals[1], vals[2])
        self.destroy()


class Cube3SenderApp:
    def __init__(self, root):
        self.root = root
        self.root.title("Cube 3 Wi-Fi Print Sender")
        self.root.geometry("540x460")
        self.root.resizable(False, False)

        self.filepath = tk.StringVar()
        self.printer_ip = tk.StringVar(value=DEFAULT_IP)
        self.status_text = tk.StringVar(value="Ready. Select a print file to send.")
        self.is_sending = False
        self.discovered_printers = {}
        self.telnet_win = None
        self.live_info = tk.StringVar(value="Status: --  |  L: --°C  |  R: --°C  |  Cart: --")
        self.auto_poll = tk.BooleanVar(value=True)
        self.light_on = None
        self.light_busy = False
        self.printer_ip.trace_add("write", lambda *_: self._reset_light_state())

        self._build_ui()
        self.start_discovery()
        self._poll_loop()

    def _build_ui(self):
        pad = {"padx": 14, "pady": 6}

        ip_frame = ttk.Frame(self.root)
        ip_frame.pack(fill="x", **pad)
        ttk.Label(ip_frame, text="Cube 3 IP Address:", width=18).pack(side="left")
        self.ip_entry = ttk.Entry(ip_frame, textvariable=self.printer_ip, width=22)
        self.ip_entry.pack(side="left", padx=(0, 6))
        self.discover_btn = ttk.Button(ip_frame, text="Discover", command=self.start_discovery)
        self.discover_btn.pack(side="left")

        sf = ttk.LabelFrame(self.root, text="Live Printer Telemetry")
        sf.pack(fill="x", padx=14, pady=5)
        ttk.Label(sf, textvariable=self.live_info, font=(UI_FONT, 9, "bold")).pack(side="left", padx=8, pady=6)
        ttk.Checkbutton(sf, text="Auto-Poll", variable=self.auto_poll).pack(side="right", padx=8)
        self.light_btn = ttk.Button(sf, text="Light: --", width=12, command=self.toggle_light)
        self.light_btn.pack(side="right", padx=(8, 0))

        file_frame = ttk.Frame(self.root)
        file_frame.pack(fill="x", **pad)
        ttk.Label(file_frame, text="Print File:", width=18).pack(side="left")
        ttk.Entry(file_frame, textvariable=self.filepath, state="readonly", width=34).pack(
            side="left", padx=(0, 6)
        )
        ttk.Button(file_frame, text="Browse...", command=self.browse_file).pack(side="left")

        btn_frame = ttk.Frame(self.root)
        btn_frame.pack(fill="x", padx=14, pady=10)
        self.send_btn = ttk.Button(btn_frame, text="Send & Start Print", command=self.start_send)
        self.send_btn.pack(side="left", expand=True, fill="x", padx=(0, 6))

        self.abort_btn = ttk.Button(btn_frame, text="Abort Active Print", command=self.abort_print)
        self.abort_btn.pack(side="left", expand=True, fill="x", padx=(6, 6))

        self.telnet_btn = ttk.Button(btn_frame, text="Telnet Diagnostics", command=self.open_telnet)
        self.telnet_btn.pack(side="left", expand=True, fill="x", padx=(0, 0))
        ttk.Label(
            self.root,            text="Telnet Diagnostics only works on patched firmware.",
            foreground="#b36b00",
        ).pack(anchor="w", padx=14)

        prog_frame = ttk.Frame(self.root)
        prog_frame.pack(fill="x", **pad)
        self.progress = ttk.Progressbar(prog_frame, orient="horizontal", mode="determinate", maximum=100)
        self.progress.pack(fill="x")
        ttk.Label(prog_frame, textvariable=self.status_text).pack(anchor="w", pady=(4, 0))

        log_frame = ttk.LabelFrame(self.root, text="Printer Log")
        log_frame.pack(fill="both", expand=True, padx=14, pady=(4, 14))
        self.log_box = tk.Text(log_frame, height=10, state="disabled", font=(MONO_FONT, 9))
        self.log_box.pack(fill="both", expand=True, padx=6, pady=6)

    def log(self, msg):
        def _append():
            self.log_box.configure(state="normal")
            self.log_box.insert("end", msg + "\n")
            self.log_box.see("end")
            self.log_box.configure(state="disabled")
        self.root.after(0, _append)

    def set_status(self, text, pct=None):
        def _update():
            self.status_text.set(text)
            if pct is not None:
                self.progress["value"] = pct
        self.root.after(0, _update)

    def start_discovery(self):
        self.discover_btn.configure(state="disabled")
        self.set_status("Scanning network for Cube 3 printers (UDP 30303)...")
        threading.Thread(target=self._discover_worker, daemon=True).start()

    def _discover_worker(self):
        states = {
            0: "Ready", 1: "Busy", 2: "Warming", 3: "Printing",
            4: "Paused", 5: "Cooling", 12: "Receiving"
        }
        found_ips = set()
        sock = None
        try:
            sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            sock.bind(("0.0.0.0", 0))
            sock.settimeout(0.5)

            probes = [
                b"Discovery: Who is out there?\r\n",
                b'{"header":{"msg_type":1,"msg_method":1,"version":1},"payload":{}}\x00',
            ]
            for probe in probes:
                sock.sendto(probe, ("255.255.255.255", UDP_DISCOVERY_PORT))

            deadline = time.time() + 2.5
            while time.time() < deadline:
                try:
                    _, addr = sock.recvfrom(4096)
                    found_ips.add(addr[0])
                except socket.timeout:
                    pass
        except Exception as e:
            self.log(f"Discovery error: {e}")
        finally:
            if sock:
                try:
                    sock.close()
                except Exception:
                    pass

        printers = []
        for ip in sorted(found_ips):
            name, st_str = "Cube 3", "Online"
            try:
                s = socket.create_connection((ip, CONTROL_PORT), timeout=2.0)
                s.settimeout(2.0)
                send_json(s, {"header": {"msg_type": 1, "msg_method": 15, "version": 1}, "payload": {}})
                send_json(s, {"header": {"msg_type": 1, "msg_method": 19, "version": 1}, "payload": {}})
                time.sleep(0.25)
                msgs = recv_json(s)
                s.close()
                for m in msgs:
                    hdr = m.get("header", {})
                    p = m.get("payload", {})
                    if hdr.get("msg_type") == 2 and hdr.get("msg_method") == 15:
                        name = p.get("device_name", name)
                    elif hdr.get("msg_type") == 2 and hdr.get("msg_method") == 19:
                        st = p.get("device_state")
                        if st is not None:
                            st_str = states.get(st, f"State {st}")
            except Exception:
                st_str = "Busy / Unreachable"
            printers.append({"name": name, "ip": ip, "status": st_str})

        def _finish():
            self.discover_btn.configure(state="normal")
            if printers:
                self.discovered_printers = {p["ip"]: p for p in printers}
                self.log("Discovered: " + ", ".join(f"{p['name']} ({p['ip']} - {p['status']})" for p in printers))
                self.set_status(f"Found {len(printers)} printer(s).")

                def _apply(sel_name, sel_ip, sel_status):
                    self.printer_ip.set(sel_ip)
                    self.set_status(f"Selected {sel_name} ({sel_ip}) — {sel_status}")
                    self.log(f"Selected printer: {sel_name} at {sel_ip}")

                PrinterPickerDialog(self.root, printers, _apply)
            else:
                self.log("No Cube 3 printers responded to UDP discovery.")
                self.set_status("No printers found — using current IP.")

        self.root.after(0, _finish)

    def browse_file(self):
        path = filedialog.askopenfilename(
            title="Select a Print File",
            filetypes=[
                ("Cube 3 Files", "*.cube3"),
            ],
        )
        if path:
            self.filepath.set(path)
            size_mb = os.path.getsize(path) / (1024 * 1024)
            self.set_status(f"Selected: {os.path.basename(path)} ({size_mb:.2f} MB)", 0)

    def start_send(self):
        if self.is_sending:
            return
        path = self.filepath.get().strip()
        ip = self.printer_ip.get().strip()
        if not path or not os.path.isfile(path):
            messagebox.showwarning("No File", "Please choose a valid print file first.")
            return
        if not ip:
            messagebox.showwarning("No IP", "Please enter your Cube 3's IP address.")
            return

        self.is_sending = True
        self.send_btn.configure(state="disabled")
        threading.Thread(target=self._send_worker, args=(ip, path), daemon=True).start()

    def _send_worker(self, ip, filepath):
        ctrl = None
        data_sock = None
        temporary_path = None
        try:
            source_name = os.path.basename(filepath)
            if source_name.lower().endswith(CUBE3_EXTENSION):
                self.log(f"{source_name} is already Cube 3 format - sending unchanged.")
                self.set_status("Reading Cube 3 file...", 0)
                filename, cube3_data, temporary_path = prepare_print_file(filepath)
            else:
                self.log(f"Encoding {source_name} to Cube 3 format...")
                self.set_status("Encoding to Cube 3 format...", 0)

                def _encoding_progress(fraction):
                    pct = fraction * 100
                    self.set_status(f"Encoding to Cube 3 format: {pct:.0f}%", pct)

                filename, cube3_data, temporary_path = prepare_print_file(
                    filepath, progress=_encoding_progress
                )
                self.log(f"Encoded {source_name} -> {filename} (temporary file).")
                self.set_status("Encoding complete. Preparing upload...", 0)

            package_bytes = struct.pack("<Q", len(cube3_data)) + cube3_data
            total_bytes = len(package_bytes)

            self.set_status("Connecting to printer...", 0)
            self.log(f"Connecting to {ip}:{CONTROL_PORT}...")
            ctrl = socket.create_connection((ip, CONTROL_PORT), timeout=10)
            ctrl.settimeout(10)

            send_json(ctrl, {"header": {"msg_type": 1, "msg_method": 10, "version": 1}, "payload": {}})
            send_json(ctrl, {"header": {"msg_type": 1, "msg_method": 15, "version": 1}, "payload": {}})
            time.sleep(0.3)
            try:
                recv_json(ctrl)
            except socket.timeout:
                pass

            send_json(
                ctrl,
                {
                    "header": {"msg_type": 1, "msg_method": 102, "version": 1},
                    "payload": {"file_name": filename, "file_size": 0},
                },
            )

            data_port = 30305
            while True:
                msgs = recv_json(ctrl)
                for m in msgs:
                    hdr = m.get("header", {})
                    if hdr.get("msg_method") == 102 and hdr.get("msg_type") == 2:
                        data_port = m.get("payload", {}).get("port", 30305)
                        break
                else:
                    continue
                break

            self.log(f"Session ready -> Streaming to port {data_port}...")
            time.sleep(0.2)
            data_sock = socket.create_connection((ip, data_port), timeout=15)

            min_chunk = 8192
            max_chunk = 131072
            chunk_size = 32768
            data_sock.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, chunk_size)

            start_time = time.time()
            sent = 0
            while sent < total_bytes:
                step_start = time.time()
                chunk = package_bytes[sent : sent + chunk_size]
                data_sock.sendall(chunk)
                step_elapsed = max(0.001, time.time() - step_start)
                sent += len(chunk)

                total_elapsed = max(0.01, time.time() - start_time)
                speed_kbps = (sent / 1024) / total_elapsed
                pct = (sent / total_bytes) * 100
                self.set_status(f"Uploading: {pct:.1f}% ({speed_kbps:.1f} KB/s, {chunk_size // 1024} KB)", pct)

                # Adapt chunk size based on last write duration: grow on fast writes, shrink on slow ones.
                step_kbps = (len(chunk) / 1024) / step_elapsed
                if step_elapsed > 0.25 or step_kbps < 64:
                    next_chunk = max(min_chunk, chunk_size // 2)
                elif step_elapsed < 0.05 and step_kbps > 256:
                    next_chunk = min(max_chunk, chunk_size * 2)
                else:
                    next_chunk = chunk_size

                if next_chunk != chunk_size:
                    chunk_size = next_chunk
                    try:
                        data_sock.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, chunk_size)
                    except OSError:
                        pass

            self.log("Upload finished. Waiting for CRC verification...")
            self.set_status("Verifying file on printer...", 100)
            ctrl.settimeout(2.0)
            file_verified = False
            for _ in range(30):
                try:
                    msgs = recv_json(ctrl)
                    for m in msgs:
                        self.log(f"Printer: {m}")
                        hdr = m.get("header", {})
                        if hdr.get("msg_method") == 24:
                            if m.get("payload", {}).get("file_state") == 0:
                                file_verified = True
                            else:
                                raise RuntimeError(f"Verification failed: {m}")
                except socket.timeout:
                    send_json(ctrl, {"header": {"msg_type": 1, "msg_method": 15, "version": 1}, "payload": {}})
                if file_verified:
                    break

            data_sock.close()
            data_sock = None

            if not file_verified:
                raise RuntimeError("Timed out waiting for file verification.")

            # The printer has confirmed the CRC, so the encoded copy is no
            # longer needed. Pass-through uploads have no temporary file.
            if temporary_path:
                remove_temporary_file(temporary_path)
                self.log("CRC verified - deleted temporary encoded file.")
                temporary_path = None

            self.log("File verified! Sending BUILD_START...")
            self.set_status("Starting print...", 100)
            send_json(
                ctrl,
                {
                    "header": {"msg_type": 1, "msg_method": 11, "version": 1},
                    "payload": {"file_name": filename, "timestamp": ""},
                },
            )
            ctrl.settimeout(10.0)
            while True:
                msgs = recv_json(ctrl)
                if not msgs:
                    break
                for m in msgs:
                    self.log(f"Printer: {m}")
                    hdr = m.get("header", {})
                    if hdr.get("msg_method") == 11:
                        payload = m.get("payload", {})
                        if hdr.get("msg_type") == 2 and "build_id" in payload:
                            build_id = payload["build_id"]
                            self.set_status(f"Printing started! (Build ID: {build_id})", 100)
                            self.log(f"SUCCESS! Build ID: {build_id}")
                            return
                        else:
                            self.set_status("Start failed — check log.", 0)
                            self.log(f"ERROR: {payload}")
                            return
        except Exception as e:
            self.log(f"Error: {e}")
            self.set_status(f"Failed: {e}", 0)
        finally:
            if temporary_path:
                remove_temporary_file(temporary_path)
                self.log("Cleaned up temporary encoded file.")
            if data_sock:
                try:
                    data_sock.close()
                except Exception:
                    pass
            if ctrl:
                try:
                    ctrl.close()
                except Exception:
                    pass
            self.is_sending = False
            self.root.after(0, lambda: self.send_btn.configure(state="normal"))

    def _poll_loop(self):
        if self.auto_poll.get() and not self.is_sending:
            threading.Thread(target=self._poll_once, daemon=True).start()
        self.root.after(4000, self._poll_loop)

    def _poll_once(self):
        ip = self.printer_ip.get().strip()
        if not ip or not re.fullmatch(r"\d{1,3}(\.\d{1,3}){3}", ip):
            return
        states = {
            0: "Ready", 1: "Busy", 2: "Warming", 3: "Printing",
            4: "Paused", 5: "Cooling", 12: "Receiving"
        }
        try:
            s = socket.create_connection((ip, CONTROL_PORT), timeout=2.0)
            s.settimeout(2.0)
            for mm in (19, 22, 14):
                send_json(s, {"header": {"msg_type": 1, "msg_method": mm, "version": 1}, "payload": {}})
            time.sleep(0.25)
            msgs = recv_json(s)
            s.close()

            st_str, cart_str, temp_str, prog_str = "Online", "--", "--", ""
            for m in msgs:
                hdr = m.get("header", {})
                if hdr.get("msg_type") != 2:
                    continue
                mm = hdr.get("msg_method")
                p = m.get("payload", {})
                if mm == 19:
                    st = p.get("device_state")
                    if st is not None:
                        st_str = states.get(st, f"State {st}")
                    carts = p.get("cartridge", [])
                    if len(carts) >= 2:
                        l_c = f"{carts[0]['cartridge_percent_remain']}%" if carts[0].get("is_present") else "Empty"
                        r_c = f"{carts[1]['cartridge_percent_remain']}%" if carts[1].get("is_present") else "Empty"
                        cart_str = f"L:{l_c} R:{r_c}"
                elif mm == 22:
                    cur = p.get("current_temp", [])
                    tgt = p.get("target_temp", [])
                    if len(cur) >= 2:
                        l_t = f"{cur[0]}/{tgt[0]}°C" if len(tgt) >= 2 and tgt[0] > 0 else f"{cur[0]}°C"
                        r_t = f"{cur[1]}/{tgt[1]}°C" if len(tgt) >= 2 and tgt[1] > 0 else f"{cur[1]}°C"
                        temp_str = f"L:{l_t} R:{r_t}"
                elif mm == 14 and "percent_complete" in p:
                    prog_str = f" ({p['percent_complete']}%)"

            text = f"Status: {st_str}{prog_str}  |  Jets: {temp_str}  |  Cart: {cart_str}"
            self.root.after(0, lambda: self.live_info.set(text))
        except Exception:
            self.root.after(0, lambda: self.live_info.set("Status: Offline / Unreachable"))

    def open_telnet(self):
        ip = self.printer_ip.get().strip()
        if not ip or not re.fullmatch(r"\d{1,3}(\.\d{1,3}){3}", ip):
            messagebox.showwarning("No IP", "Please enter or discover a valid Cube 3 IP address first.")
            return
        if self.telnet_win is not None and self.telnet_win.winfo_exists():
            self.telnet_win.lift()
            self.telnet_win.focus_force()
            return
        self.set_status("Checking Telnet port 23...")
        threading.Thread(target=self._check_and_open_telnet, args=(ip,), daemon=True).start()

    def _check_and_open_telnet(self, ip):
        is_open = False
        try:
            with socket.create_connection((ip, TELNET_PORT), timeout=1.5):
                is_open = True
        except Exception:
            is_open = False

        def _finish():
            self.set_status("Ready.")
            if is_open:
                self.telnet_win = TelnetDiagnosticsWindow(self.root, ip)
            else:
                messagebox.showinfo(
                    "Telnet Unavailable",
                    "Your firmware isn't patched — this option isn't available."
                )

        self.root.after(0, _finish)

    def abort_print(self):
        ip = self.printer_ip.get().strip()
        if not ip:
            return
        try:
            s = socket.create_connection((ip, CONTROL_PORT), timeout=5)
            send_json(s, {"header": {"msg_type": 1, "msg_method": 12, "version": 1}, "payload": {}})
            time.sleep(0.3)
            s.close()
            self.log("Sent BUILD_ABORT command to printer.")
            self.set_status("Abort command sent.")
        except Exception as e:
            self.log(f"Abort failed: {e}")

    def _reset_light_state(self):
        self.light_on = None
        if getattr(self, "light_btn", None) is not None:
            self.light_btn.configure(text="Light: --")

    def toggle_light(self):
        if self.light_busy:
            return
        ip = self.printer_ip.get().strip()
        if not ip or not re.fullmatch(r"\d{1,3}(\.\d{1,3}){3}", ip):
            messagebox.showwarning("No IP", "Please enter or discover a valid Cube 3 IP address first.")
            return

        self.light_busy = True
        self.light_btn.configure(state="disabled")
        # Unknown state (first press) -> plain toggle with empty payload.
        # Otherwise ask for the opposite of the last reported state.
        desired = None if self.light_on is None else (not self.light_on)
        threading.Thread(target=self._light_worker, args=(ip, desired), daemon=True).start()

    def _light_worker(self, ip, desired):
        current = None
        try:
            payload = {} if desired is None else {"lights_on": desired}
            with socket.create_connection((ip, CONTROL_PORT), timeout=5) as s:
                s.settimeout(3.0)

                def _round():
                    send_json(
                        s,
                        {
                            "header": {"msg_type": 1, "msg_method": LIGHT_METHOD, "version": 1},
                            "payload": payload,
                        },
                    )
                    try:
                        return extract_lights_on(recv_json(s))
                    except socket.timeout:
                        return None

                current = _round()
                # Firmware sometimes toggles instead of honouring the requested
                # state, so send one more command if the report disagrees.
                if desired is not None and current is not None and current != desired:
                    time.sleep(0.25)
                    current = _round()

            self.log(
                "Printer light command sent -> "
                + ("state unknown" if current is None else ("on" if current else "off"))
            )
        except Exception as e:
            self.log(f"Light toggle failed: {e}")
            self.set_status(f"Light toggle failed: {e}", 0)
        finally:
            def _finish():
                if current is not None:
                    self.light_on = current
                    self.light_btn.configure(text=f"Light: {'On' if current else 'Off'}")
                self.light_btn.configure(state="normal")
                self.light_busy = False

            self.root.after(0, _finish)


class TelnetDiagnosticsWindow(tk.Toplevel):
    def __init__(self, parent, ip):
        super().__init__(parent)
        self.title(f"Telnet Diagnostics - {ip}")
        self.geometry("720x480")
        self.minsize(480, 300)

        self.ip = ip
        self.sock = None
        self.closing = False
        self.state_text = tk.StringVar(value="Disconnected")

        self._build_ui()
        self.protocol("WM_DELETE_WINDOW", self.on_close)
        self.connect()

    def _build_ui(self):
        ttk.Label(
            self,
            text="Patched firmware only: stock firmware does not expose this telnet service.",
            foreground="#b36b00",
        ).pack(anchor="w", padx=10, pady=(10, 0))

        top = ttk.Frame(self)
        top.pack(fill="x", padx=10, pady=(10, 4))
        ttk.Label(top, text="Status:").pack(side="left")
        ttk.Label(top, textvariable=self.state_text, width=14).pack(side="left", padx=(4, 10))
        ttk.Button(top, text="Save Log...", command=self.save_log).pack(side="right")
        ttk.Button(top, text="Clear", command=self.clear_log).pack(side="right", padx=(0, 6))
        ttk.Button(top, text="Reconnect", command=self.reconnect).pack(side="right", padx=(0, 6))

        text_frame = ttk.Frame(self)
        text_frame.pack(fill="both", expand=True, padx=10, pady=(4, 10))
        self.log_box = tk.Text(text_frame, state="disabled", font=(MONO_FONT, 9), wrap="word")
        scroll = ttk.Scrollbar(text_frame, orient="vertical", command=self.log_box.yview)
        self.log_box.configure(yscrollcommand=scroll.set)
        scroll.pack(side="right", fill="y")
        self.log_box.pack(side="left", fill="both", expand=True)
        self.log_box.tag_configure("sent", foreground="#2a6fdb")
        self.log_box.tag_configure("info", foreground="#888888")

    # ---------- thread-safe UI helpers ----------
    def append(self, text, tag=None):
        text = text.replace("\r\n", "\n").replace("\r", "")

        def _do():
            try:
                self.log_box.configure(state="normal")
                self.log_box.insert("end", text, tag) if tag else self.log_box.insert("end", text)
                self.log_box.see("end")
                self.log_box.configure(state="disabled")
            except tk.TclError:
                pass

        try:
            self.after(0, _do)
        except (tk.TclError, RuntimeError):
            pass

    def set_state(self, text):
        try:
            self.after(0, lambda: self.state_text.set(text))
        except (tk.TclError, RuntimeError):
            pass

    # ---------- connection handling ----------
    def connect(self):
        self.disconnect(send_quit=False)
        self.set_state("Connecting...")
        threading.Thread(target=self._connect_worker, daemon=True).start()

    def reconnect(self):
        self.append("\n[Reconnecting...]\n", "info")
        self.connect()

    def _connect_worker(self):
        try:
            self.append(f"[Connecting to {self.ip}:{TELNET_PORT}...]\n", "info")
            s = socket.create_connection((self.ip, TELNET_PORT), timeout=5)
            s.settimeout(None)
        except Exception as e:
            self.append(f"[Connection failed: {e}]\n", "info")
            self.append("[Telnet is only available on patched firmware.]\n", "info")
            self.set_state("Disconnected")
            return

        if self.closing:
            s.close()
            return

        self.sock = s
        self.set_state("Connected")
        self.append("[Connected]\n", "info")
        threading.Thread(target=self._reader, args=(s,), daemon=True).start()

        # Login is always sent: the printer's read-only telnet only accepts these credentials.
        time.sleep(0.5)
        self.send_text("3d")
        time.sleep(0.5)
        self.send_text("print3d")

    def _reader(self, s):
        while True:
            try:
                data = s.recv(4096)
            except OSError:
                break
            if not data:
                break
            cleaned = strip_telnet_iac(data)
            if cleaned:
                self.append(cleaned.decode("latin1", errors="ignore"))
        if s is self.sock:
            self.sock = None
            self.append("\n[Disconnected]\n", "info")
            self.set_state("Disconnected")

    def disconnect(self, send_quit=True):
        s = self.sock
        self.sock = None
        if s:
            if send_quit:
                try:
                    s.sendall(b"q\n")
                except OSError:
                    pass
            try:
                s.close()
            except OSError:
                pass

    # ---------- sending ----------
    def send_text(self, text):
        s = self.sock
        if not s:
            self.append("[Not connected]\n", "info")
            return
        try:
            s.sendall(text.encode("ascii", errors="ignore") + b"\n")
            self.append(f"> {text}\n", "sent")
        except OSError as e:
            self.append(f"[Send failed: {e}]\n", "info")

    # ---------- misc ----------
    def clear_log(self):
        self.log_box.configure(state="normal")
        self.log_box.delete("1.0", "end")
        self.log_box.configure(state="disabled")

    def save_log(self):
        path = filedialog.asksaveasfilename(
            parent=self,
            defaultextension=".txt",
            initialfile="cube3_telnet_log.txt",
            filetypes=[("Text Files", "*.txt"), ("All Files", "*.*")],
        )
        if path:
            with open(path, "w", encoding="utf-8") as f:
                f.write(self.log_box.get("1.0", "end"))

    def on_close(self):
        self.closing = True
        self.disconnect(send_quit=True)
        self.destroy()


if __name__ == "__main__":
    root = tk.Tk()
    Cube3SenderApp(root)
    root.mainloop()
