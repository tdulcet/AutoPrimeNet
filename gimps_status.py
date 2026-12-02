#!/usr/bin/env python3

"""Read Prime95/MPrime, Mlucas, GpuOwl, PRPLL, PrMers, CUDALucas, CUDAPm1, mfaktc, mfakto and PrimePath save/checkpoint and proof files, and display status of them."""

# Adapted from: https://github.com/sethtroisi/prime95/blob/py_status_report/prime95_status.py

# Copyright (c) 2021-2024 Seth Troisi and Teal Dulcet
#
# This program is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, version 3.
#
# This program is distributed in the hope that it will be useful, but
# WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the GNU
# General Public License for more details.
#
# You should have received a copy of the GNU General Public License
# along with this program. If not, see <http://www.gnu.org/licenses/>.

__lazy_modules__ = type("_", (), {"__contains__": lambda *_: True})()

import argparse
import binascii
import bisect
import concurrent.futures
import ctypes
import glob
import hashlib
import json
import locale
import logging
import math
import multiprocessing
import os
import re
import struct
import sys
import time
import unicodedata
from array import array
from ctypes.util import find_library
from datetime import datetime, timedelta
from enum import Enum
from itertools import chain

if sys.version_info >= (3, 7):
	# Python 3.7+
	OrderedDict = dict
else:
	from collections import OrderedDict


if sys.version_info >= (3, 8):
	# Python 3.8+
	from math import isqrt

	def invmod(a, n):
		"""Return the multiplicative inverse of a modulo n, raising ValueError if none exists."""
		return pow(a, -1, n)

else:

	def isqrt(n):
		"""Return the integer square root of a nonnegative integer."""
		if n < 0:
			msg = "isqrt() argument must be nonnegative"
			raise ValueError(msg)
		if not n:
			return 0

		c = (n.bit_length() - 1) >> 1
		a = 1
		d = 0
		for s in reversed(range(c.bit_length())):
			# Loop invariant: (a-1)**2 < (n >> 2*(c - d)) < (a+1)**2
			e = d
			d = c >> s
			a = (a << d - e - 1) + (n >> (c << 1) - e - d + 1) // a

		return a - (a * a > n)

	def invmod(a, n):
		"""Return the multiplicative inverse of a modulo n, raising ValueError if none exists."""
		b = 1
		c = 0
		while n:
			q, r = divmod(a, n)
			a, b, c, n = n, c, b - q * c, r

		if a == 1:
			return b

		msg = "Not invertible"
		raise ValueError(msg)


def integer_root(n, k):
	"""Return the floor of the kth root of nonnegative integer n."""
	if k == 1:
		return n
	if k == 2:
		return isqrt(n)

	lo = 1
	hi = 1 << ((n.bit_length() + k - 1) // k)
	while lo < hi:
		mid = (lo + hi + 1) >> 1
		if mid**k <= n:
			lo = mid
		else:
			hi = mid - 1
	return lo


if sys.platform != "win32":
	libc = ctypes.CDLL(None)
	libc.wcswidth.argtypes = (ctypes.c_wchar_p, ctypes.c_size_t)
	# libc.wcswidth.restype = ctypes.c_int

	def wcswidth(astr):
		"""Return the terminal-column width of a string using the platform wcswidth function."""
		return libc.wcswidth(astr, len(astr))

elif hasattr(unicodedata, "iter_graphemes"):  # Python 3.15+

	def wcswidth(astr):
		"""Return the number of grapheme clusters as a Windows display-width fallback."""
		return len(tuple(unicodedata.iter_graphemes(astr)))

else:
	# Only supports ASCII characters on Windows
	# Would need the wcwidth library to support Unicode characters
	# from wcwidth import wcswidth
	wcswidth = len

executor = concurrent.futures.ThreadPoolExecutor(multiprocessing.cpu_count())
futures = []

locale.setlocale(locale.LC_ALL, "")

# Prime95/MPrime constants

CERT_MAGICNUM = 0x8F729AB1
FACTOR_MAGICNUM = 0x1567234D
LL_MAGICNUM = 0x2C7330A8
PRP_MAGICNUM = 0x87F2A91B
ECM_MAGICNUM = 0x1725BCD9
PM1_MAGICNUM = 0x317A394B
PP1_MAGICNUM = 0x912A374A

CERT_VERSION = 1
FACTOR_VERSION = 1
LL_VERSION = 1
PRP_VERSION = 7
ECM_VERSION = 6
PM1_VERSION = 8
PP1_VERSION = 2

# Mlucas constants

TEST_TYPE_PRIMALITY = 1
TEST_TYPE_PRP = 2
TEST_TYPE_PM1 = 3

MODULUS_TYPE_MERSENNE = 1
# MODULUS_TYPE_MERSMERS = 2
MODULUS_TYPE_FERMAT = 3
# MODULUS_TYPE_GENFFTMUL = 4

# GpuOwl headers

# Exponent, iteration, 0, hash
# HEADER_v1 = "OWL LL 1 %u %u 0 %" SCNx64 "\n"
LL_v1_RE = re.compile(rb"^OWL LL (1) (\d+) (\d+) 0 ([\da-f]+)$")

# E, k, CRC
# LL_v1 = "OWL LL 1 E=%u k=%u CRC=%u\n"
LL_v1a_RE = re.compile(rb"^OWL LL (1) E=(\d+) k=(\d+) CRC=(\d+)$")

# # OWL 1 <exponent> <iteration> <width> <height> <sum> <nErrors>
# # HEADER = "OWL 1 %d %d %d %d %d %d\n"

# # OWL 2 <exponent> <iteration> <nErrors>
# # HEADER = "OWL 2 %d %d %d\n"

# # <exponent> <iteration> <nErrors> <check-step>
# # HEADER = "OWL 3 %d %d %d %d\n"
# # HEADER = "OWL 3 %u %u %d %u\n"

# # <exponent> <iteration> <nErrors> <check-step> <checksum>
# # HEADER = "OWL 4 %d %d %d %d %016llx\n"
# # HEADER = "OWL 4 %u %u %d %u %016llx\n"

# # HEADER_R = R"(OWL 5
# # Comment: %255[^
# # ]
# # Type: PRP
# # Exponent: %d
# # Iteration: %d
# # PRP-block-size: %d
# # Residue-64: 0x%016llx
# # Errors: %d
# # End-of-header:
# # \0)";
# # HEADER_R = R"(OWL 5
# # Comment: %255[^
# # ]
# # Type: PRP
# # Exponent: %u
# # Iteration: %u
# # PRP-block-size: %u
# # Residue-64: 0x%016llx
# # Errors: %d
# # End-of-header:
# # \0)";

# # Exponent, iteration, block-size, res64, nErrors.
# # HEADER = "OWL PRP 6 %u %u %u %016llx %d\n"
# # HEADER = "OWL PRP 6 %u %u %u %016llx %u\n"

# # E, k, B1, blockSize, res64
# # HEADER = "OWL PRPF 1 %u %u %u %u %016llx\n"

# # Exponent, iteration, B1, block-size, res64.
# # HEADER_v7 = "OWL PRP 7 %u %u %u %u %016llx\n"

# # Exponent, iteration, B1, block-size, res64, stage, nBitsBase
# # HEADER_v8 = "OWL PRP 8 %u %u %u %u %016llx %u %u\n"

# Exponent, iteration, block-size, res64
# HEADER_v9  = "OWL PRP 9 %u %u %u %016llx\n"
PRP_v9_RE = re.compile(rb"^OWL PRP (9) (\d+) (\d+) (\d+) ([\da-f]{16})$")

# E, k, block-size, res64, nErrors
# PRP_v10 = "OWL PRP 10 %u %u %u %016" SCNx64 " %u\n"
PRP_v10_RE = re.compile(rb"^OWL PRP (10) (\d+) (\d+) (\d+) ([\da-f]{16}) (\d+)$")

# Exponent, iteration, block-size, res64, nErrors
# HEADER_v11 = "OWL PRP 11 %u %u %u %016" SCNx64 " %u\n"
# Exponent, iteration, block-size, res64, nErrors, B1, nBits, start, nextK, crc
# PRP_v11 = "OWL PRP 11 %u %u %u %016" SCNx64 " %u %u %u %u %u %u\n"
PRP_v11_RE = re.compile(rb"^OWL PRP (11) (\d+) (\d+) (\d+) ([\da-f]{16}) (\d+)(?: (\d+) (\d+) (\d+) (\d+) (\d+))?$")

# E, k, block-size, res64, nErrors, CRC
# PRP_v12 = "OWL PRP 12 %u %u %u %016" SCNx64 " %u %u\n"
PRP_v12_RE = re.compile(rb"^OWL PRP (12) (\d+) (\d+) (\d+) ([\da-f]{16}) (\d+) (\d+)$")

# # Exponent, iteration, total-iterations, B1.
# # HEADER = "OWL PF 1 %u %u %u %u\n"

# # Exponent, iteration, B1.
# # HEADER = "OWL P-1 1 %u %u %u

# Exponent, B1, iteration, nBits
# HEADER_v1 = "OWL PM1 1 %u %u %u %u\n"
# HEADER_v1 = "OWL P1 1 %u %u %u %u\n"
P1_v1_RE = re.compile(rb"^OWL PM?1 (1) (\d+) (\d+) (\d+) (\d+)$")

# E, B1, k, nextK, CRC
# P1_v2 = "OWL P1 2 %u %u %u %u %u\n"
P1_v2_RE = re.compile(rb"^OWL P1 (2) (\d+) (\d+) (\d+) (\d+) (\d+)$")

# P1_v3 = "OWL P1 3 E=%u B1=%u k=%u block=%u\n"
# P1_v3 = "OWL P1 3 E=%u B1=%u k=%u\n"
P1_v3_RE = re.compile(rb"^OWL P1 (3) E=(\d+) B1=(\d+) k=(\d+)(?: block=(\d+))?$")

# E, B1, CRC
# P1Final_v1 = "OWL P1F 1 %u %u %u\n"
P1Final_v1_RE = re.compile(rb"^OWL P1F (1) (\d+) (\d+) (\d+)$")

# Exponent, B1, B2, nWords, kDone
# HEADER_v1 = "OWL P2 1 %u %u %u %u 2880 %u\n"
P2_v1_RE = re.compile(rb"^OWL P2 (1) (\d+) (\d+) (\d+) (\d+) 2880 (\d+)$")

# E, B1, B2, CRC
# P2_v2 = "OWL P2 2 %u %u %u %u\n"
# E, B1, B2
# P2_v2 = "OWL P2 2 %u %u %u\n"
P2_v2_RE = re.compile(rb"^OWL P2 (2) (\d+) (\d+) (\d+)(?: (\d+))?$")

# E, B1, B2, D, nBuf, nextBlock
# P2_v3 = "OWL P2 3 %u %u %u %u %u %u\n"
P2_v3_RE = re.compile(rb"^OWL P2 (3) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)$")

# # Exponent, bitLo, classDone, classTotal.
# # HEADER = "OWL TF 1 %d %d %d %d\n"

# # Exponent, bitLo, bitHi, classDone, classTotal.
# # HEADER = "OWL TF 2 %d %d %d %d %d\n"
# # HEADER = "OWL TF 2 %u %d %d %d %d\n"
# # HEADER = "OWL TF 2 %u %u %u %u %u\n"
TF_v2_RE = re.compile(rb"^OWL TF (2) (\d+) (\d+) (\d+) (\d+) (\d+)$")

# mfaktc/mfakto headers

# "%s%u %d %d %d %s: %d %d %s %llu %08X", NAME_NUMBERS, exp, bit_min, bit_max, NUM_CLASSES, MFAKTC_VERSION, cur_class, num_factors, strlen(factors_string) ? factors_string : "0", bit_level_time, i
MFAKTC_TF_RE = re.compile(
	rb'^([MW])(\d+) (\d+) (\d+) (\d+) ([^\s:]+): (\d+) (\d+) (?:(0|"\d+"(?:,"\d+")*|\d+(?:,\d+)*) (\d+) )?([\dA-F]{8})$'
)

# "%u %d %d %d %s: %d %d %s %llu %08X\n", exp, bit_min, bit_max, mystuff.num_classes, MFAKTO_VERSION, cur_class, num_factors, strlen(factors_string) ? factors_string : "0", bit_level_time, i
MFAKTO_TF_RE = re.compile(
	rb'^(\d+) (\d+) (\d+) (\d+) (mfakto [^\s:]+): (\d+) (\d+) (?:(0|"\d+"(?:,"\d+")*|\d+(?:,\d+)*) (\d+) )?([\dA-F]{8})$'
)

PRIMEPATH_TF_RE = re.compile(rb"""^exponent (\d+)
bit_lo (\d+)
bit_hi (\d+)
current_k (\d+)
tested (\d+)
elapsed_sec (\d+(?:\.\d+)?)
assignment_key (.*)
timestamp (\d+-\d{2}-\d{2} \d{2}:\d{2}:\d{2})""")

PROOF_NUMBER_RE = re.compile(rb"^(\()?([MF]?(\d+)|(?:(\d+)\*)?(\d+)\^(\d+)([+-]\d+))(?(1)\))(?:/(\d+(?:/\d+)*))?$")

# PRPLL headers

# LL_v13 = "OWL LL 13 N=1*2^%u-1 k=%u time=%lf\n"
# LL_v13 = "OWL LL 13 N=1*2^%" PRIu64 "-1 k=%" PRIu64 " time=%lf\n"
LL_v13_RE = re.compile(rb"^OWL LL (13) N=1\*2\^(\d+)-1 k=(\d+) time=(\d+(?:\.\d+)?)$")

# LLV_v1 = "OWL LLV 1 N=1*2^%" PRIu64 "-1 k=%" PRIu64 " time=%lf\n"
LLV_v1_RE = re.compile(rb"^OWL LLV (1) N=1\*2\^(\d+)-1 k=(\d+) time=(\d+(?:\.\d+)?)$")

# PRP_v13 = "OWL PRP 13 N=1*2^%u-1 k=%u block=%u res64=%016" SCNx64 " err=%u time=%lf\n"
# PRP_v13 = "OWL PRP 13 N=1*2^%" PRIu64 "-1 k=%" PRIu64 " block=%u res64=%016" SCNx64 " err=%u time=%lf\n"
PRP_v13_RE = re.compile(rb"^OWL PRP (13) N=1\*2\^(\d+)-1 k=(\d+) block=(\d+) res64=([\da-f]{16}) err=(\d+) time=(\d+(?:\.\d+)?)$")

# PRP_v14 = "OWL PRP 14 N=1*2^%" PRIu64 "-1 k=%" PRIu64 " block=%u res64=%016" SCNx64 " err=%u time=%lf shift=%" PRIu64 "\n"
PRP_v14_RE = re.compile(
	rb"^OWL PRP (14) N=1\*2\^(\d+)-1 k=(\d+) block=(\d+) res64=([\da-f]{16}) err=(\d+) time=(\d+(?:\.\d+)?) shift=(\d+)$"
)

# CERT_v1 = "OWL CERT 1 N=1*2^%" PRIu64 "-1 k=%" PRIu64 " squarings=%" PRIu64 " time=%lf\n"
CERT_v1_RE = re.compile(rb"^OWL CERT (1) N=1\*2\^(\d+)-1 k=(\d+) squarings=(\d+) time=(\d+(?:\.\d+)?)$")

# CERT_v2 = "OWL CERT 2 N=1*2^%" PRIu64 "-1 k=%" PRIu64 " squarings=%" PRIu64 " err=%u time=%lf\n"
CERT_v2_RE = re.compile(rb"^OWL CERT (2) N=1\*2\^(\d+)-1 k=(\d+) squarings=(\d+) err=(\d+) time=(\d+(?:\.\d+)?)$")

# CERT_v2_shift = "OWL CERT 2 N=1*2^%" PRIu64 "-1 k=%" PRIu64 " squarings=%" PRIu64 " time=%lf shift=%" PRIu64 "\n"
CERT_v2_shift_RE = re.compile(rb"^OWL CERT (2) N=1\*2\^(\d+)-1 k=(\d+) squarings=(\d+) time=(\d+(?:\.\d+)?) shift=(\d+)$")

# CERT_v3 = "OWL CERT 3 N=1*2^%" PRIu64 "-1 k=%" PRIu64 " squarings=%" PRIu64 " err=%u time=%lf shift=%" PRIu64 "\n"
CERT_v3_RE = re.compile(rb"^OWL CERT (3) N=1\*2\^(\d+)-1 k=(\d+) squarings=(\d+) err=(\d+) time=(\d+(?:\.\d+)?) shift=(\d+)$")

# P1_v1 = "OWL P1 1 N=1*2^%" PRIu64 "-1 B1=%" PRIu64 " k=%" PRIu64 " bits=%" PRIu64 " err=%u time=%lf\n"
PRPLL_P1_v1_RE = re.compile(rb"^OWL P1 (1) N=1\*2\^(\d+)-1 B1=(\d+) k=(\d+) bits=(\d+) err=(\d+) time=(\d+(?:\.\d+)?)$")

# P1_v2 = "OWL P1 2 N=1*2^%" PRIu64 "-1 B1=%" PRIu64 " B2=%" PRIu64 " k=%" PRIu64 " bits=%" PRIu64 " err=%u time=%lf\n"
PRPLL_P1_v2_RE = re.compile(rb"^OWL P1 (2) N=1\*2\^(\d+)-1 B1=(\d+) B2=(\d+) k=(\d+) bits=(\d+) err=(\d+) time=(\d+(?:\.\d+)?)$")

# P2_v1 = "OWL P2 1 N=1*2^%" PRIu64 "-1 k=%" PRIu64 " B1=%" PRIu64 " B2=%" PRIu64 " D=%u x64=%016" SCNx64 " muls=%" PRIu64 " time=%lf\n"
PRPLL_P2_v1_RE = re.compile(
	rb"^OWL P2 (1) N=1\*2\^(\d+)-1 k=(\d+) B1=(\d+) B2=(\d+) D=(\d+) x64=([\da-f]{16}) muls=(\d+) time=(\d+(?:\.\d+)?)$"
)

# P2_v2 = "OWL P2 2 N=1*2^%" PRIu64 "-1 k=%" PRIu64 " B1=%" PRIu64 " B2=%" PRIu64 " D=%u M=%u plan=%u x64=%016" SCNx64 " muls=%" PRIu64 " time=%lf\n"
PRPLL_P2_v2_RE = re.compile(
	rb"^OWL P2 (2) N=1\*2\^(\d+)-1 k=(\d+) B1=(\d+) B2=(\d+) D=(\d+) M=(\d+) plan=(\d+) x64=([\da-f]{16}) muls=(\d+) time=(\d+(?:\.\d+)?)$"
)

# P2_v3 = "OWL P2 3 N=1*2^%" PRIu64 "-1 k=%" PRIu64 " B1=%" PRIu64 " B2=%" PRIu64 " D=%u M=%u plan=%u x64=%016" SCNx64 " muls=%" PRIu64 " time=%lf errors=%u\n"
PRPLL_P2_v3_RE = re.compile(
	rb"^OWL P2 (3) N=1\*2\^(\d+)-1 k=(\d+) B1=(\d+) B2=(\d+) D=(\d+) M=(\d+) plan=(\d+) x64=([\da-f]{16}) muls=(\d+) time=(\d+(?:\.\d+)?) errors=(\d+)$"
)

# P1PRP_v1 = "OWL P1PRP 1 N=1*2^%" PRIu64 "-1 B1=%" PRIu64 " B2=%" PRIu64 " k=%" PRIu64 " prp64=%016" SCNx64 " next=%" PRIu64 " stage=%u err=%u\n"
P1PRP_v1_RE = re.compile(
	rb"^OWL P1PRP (1) N=1\*2\^(\d+)-1 B1=(\d+) B2=(\d+) k=(\d+) prp64=([\da-f]{16}) next=(\d+) stage=(\d+) err=(\d+)$"
)


PRIME95_RE = re.compile(
	r"^[pfemnc](?:[0-9]{2}[B-T][0-9]{4}|[0-9][A-Z][0-9]{5}|[A-Y][0-9]{6}|[0-9]+)(?:_[0-9]+){0,2}(?:\.(?:[0-9]{3,}|(bu([0-9]*))|bad[0-9]+))?$"
)
MLUCAS_RE = re.compile(r"^([pfq])([0-9]+)(?:\.(?:s([12])(?:_prod)?|([0-9]+)M|G))?$")
CUDALUCAS_RE = re.compile(r"^([ct])([0-9]+)$")
CUDAPM1_RE = re.compile(r"^([ct])([0-9]+)s([12])$")
GPUOWL_RE = re.compile(
	r"(?:(?:ll-)?([0-9]+)"
	+ re.escape(os.sep)
	+ r"(?:([0-9]+)(?:-([0-9]+)\.(?:ll|prp|p1final|p2)|(?:-[0-9]+-([0-9]+))?\.p1|(-old)?\.(?:(?:ll|p[12])\.)?owl)|unverified\.prp(\.bak)?)|[0-9]+(-prev)?\.(?:tf\.)?owl)$"
)
PRPLL_RE = re.compile(
	r"(?:(?:llv?|cert|p[12]|p1prp)-)?([0-9]+)"
	+ re.escape(os.sep)
	+ r"(?:[0-9]+-[0-9]+\.(llv?|prp|cert|p[12]|p1prp)|unverified\.prp)$"
)
PRMERS_RE = re.compile(
	r"^(?:(?:wagstaff_|llsafe2?_|llunsafe_)?m_([0-9]+)|pm1_(?:(?:s[34]|s2(?:_vtrace(?:_negadd|_producttree)?)?)_)?m_([0-9]+)(?:_ext)?|ecm2?_(?:te_)?m_([0-9]+)_c([0-9]+))\.ckpt(?:\.(?:old|new))?$"
)
MFAKTC_RE = re.compile(r"^([MW][0-9]+)(?:_[0-9]+-[0-9]+_[0-9]+)?\.ckp$")
MFAKTO_RE = re.compile(r"^(M[0-9]+)\.ckp(\.bu)?$")
PRIMEPATH_RE = re.compile(r"^mersenne_tf_checkpoint_M([0-9]+)\.txt$")


class SCALE(Enum):
	"""Supported human-readable unit scaling systems."""

	# none = 0
	SI = 1
	IEC = 2
	IEC_I = 3


suffix_power_char = ("", "K", "M", "G", "T", "P", "E", "Z", "Y", "R", "Q")

WORK_FACTOR = 0
WORK_TEST = 1
# WORK_DBLCHK = 2
# WORK_ADVANCEDTEST = 3
WORK_ECM = 4
WORK_PMINUS1 = 5
WORK_PPLUS1 = 6
# WORK_PFACTOR = 7
WORK_PRP = 10
WORK_CERT = 11

PRP_STATE_NORMAL = 0
PRP_STATE_DCHK_PASS1 = 10
PRP_STATE_DCHK_PASS2 = 11
PRP_STATE_GERB_START_BLOCK = 22
PRP_STATE_GERB_MID_BLOCK = 23
PRP_STATE_GERB_MID_BLOCK_MULT = 24
PRP_STATE_GERB_END_BLOCK = 25
PRP_STATE_GERB_END_BLOCK_MULT = 26
PRP_STATE_GERB_FINAL_MULT = 27

ECM_STATE_STAGE1_INIT = 0
ECM_STATE_STAGE1 = 1
ECM_STATE_MIDSTAGE = 2
ECM_STATE_STAGE2 = 3
ECM_STATE_GCD = 4

ECM_STAGE2_PAIRING = 0
ECM_STAGE2_POLYMULT = 1

ECM_STATES = ("Stage 1 Init", "Stage 1", "Midstage", "Stage 2", "GCD")
ECM_SIGMA_TYPES = ("Edwards", "Montgomery", "", "GMP-ECM param3")

PM1_STATE_STAGE0 = 0
PM1_STATE_STAGE1 = 1
PM1_STATE_MIDSTAGE = 2
PM1_STATE_STAGE2 = 3
PM1_STATE_GCD = 4
PM1_STATE_DONE = 5

PM1_STAGE2_PAIRING = 0
PM1_STAGE2_POLYMULT = 1

PM1_STATES = ("Stage 0", "Stage 1", "Midstage", "Stage 2", "GCD", "Done")

PP1_STATE_STAGE1 = 1
PP1_STATE_MIDSTAGE = 2
PP1_STATE_STAGE2 = 3
PP1_STATE_GCD = 4
PP1_STATE_DONE = 5

PP1_STATES = ("", "Stage 1", "Midstage", "Stage 2", "GCD", "Done")


class work_unit:
	"""Mutable status record populated from a GIMPS save, checkpoint, or proof file."""

	__slots__ = (
		"work_type",
		"k",
		"b",
		"n",
		"c",
		"known_factors",
		"stage",
		"pct_complete",
		"fftlen",
		"nerr_roe",
		"nerr_gcheck",
		"error_count",
		"counter",
		"shift_count",
		"res64",
		"res35m1",
		"res36m1",
		"total_time",
		"factor_found",
		"bits",
		"apass",
		"test_bits",
		"num_factors",
		"prp_base",
		"residue_type",
		"L",
		"proof_power",
		"isProbablePrime",
		"res2048",
		"proof_power_mult",
		"proof_version",
		"curve",
		"state",
		"B",
		"stage1_prime",
		"C",
		"sigma",
		"sigma_type",
		"D",
		"B2_start",
		"B_done",
		"interim_B",
		"C_done",
		"interim_C",
		"stage0_bitnum",
		"E",
		"numerator",
		"denominator",
		"version",
		"jacobi",
		"jacobi_expected",
	)

	def __init__(self, work_type=None):
		"""Initialize a work-unit status record with default values and an optional work type."""
		self.work_type = work_type
		# k*b^n+c
		self.k = 1
		self.b = 2
		self.n = 0
		self.c = -1
		self.known_factors = None
		self.fftlen = None
		self.nerr_roe = None
		self.nerr_gcheck = None
		self.error_count = None
		self.counter = None
		self.shift_count = None
		self.res64 = None
		self.res35m1 = None
		self.res36m1 = None
		self.total_time = None
		self.version = None
		self.jacobi = None
		self.jacobi_expected = None

		# Factor
		self.factor_found = None
		self.test_bits = None
		self.num_factors = None

		# PRP
		self.prp_base = None
		self.residue_type = None
		self.L = None
		self.proof_power = None
		self.isProbablePrime = None
		self.res2048 = None
		self.proof_power_mult = None
		self.proof_version = None

		# ECM
		self.C = None
		self.sigma = None
		self.D = None
		self.B2_start = None

		# P-1
		self.B_done = None
		self.interim_B = None
		self.C_done = None
		self.interim_C = None
		self.stage0_bitnum = None
		self.E = None


# CUDALucas, mfaktc and mfakto use a "CRC-32 like checksum"
REVERSE_BITS = bytes(int("{:08b}".format(i)[::-1], 2) for i in range(256))


def checkpoint_checksum(buffer):
	"""Return the CRC-32-like checkpoint checksum used by CUDALucas and mfaktc/mfakto."""
	chksum = (binascii.crc32(buffer.translate(REVERSE_BITS), 0xFFFFFFFF) & 0xFFFFFFFF) ^ 0xFFFFFFFF

	return (
		(REVERSE_BITS[chksum & 0xFF] << 24)
		| (REVERSE_BITS[(chksum >> 8) & 0xFF] << 16)
		| (REVERSE_BITS[(chksum >> 16) & 0xFF] << 8)
		| REVERSE_BITS[(chksum >> 24) & 0xFF]
	)


# Adapted from: https://github.com/tdulcet/Distributed-Computing-Scripts/blob/master/primenet.py
def exponent_to_str(assignment):
	"""Return a formatted string for a work unit's integer or exponential form."""
	if not assignment.n:
		buf = "{}".format(assignment.k + assignment.c)
	elif assignment.k != 1:
		buf = "{0.k}*{0.b}^{0.n}{0.c:+}".format(assignment)
	elif assignment.b == 2 and assignment.c == -1:
		buf = "M{.n}".format(assignment)
	else:
		cnt = 0
		temp_n = assignment.n
		while not temp_n & 1:
			temp_n >>= 1
			cnt += 1
		if assignment.b == 2 and temp_n == 1 and assignment.c == 1:
			buf = "F{}".format(cnt)
		else:
			buf = "{0.b}^{0.n}{0.c:+}".format(assignment)
	return buf


def assignment_to_str(assignment):
	"""Return a work-unit string including known factors when present."""
	buf = exponent_to_str(assignment)
	if not assignment.known_factors:
		return buf
	return "{}/{}".format("({})".format(buf) if "^" in buf else buf, "/".join(map(str, assignment.known_factors)))


def strcol(astr):
	"""Return a string display width, raising ValueError for nonprintable wide characters."""
	width = wcswidth(astr)
	if width == -1:
		msg = "wcswidth failed. Nonprintable wide character."
		raise ValueError(msg)
	return width


def output_table(rows):
	"""Print rows as a table with display-width-aware aligned columns."""
	amax = max(map(len, rows))
	for row in rows:
		row.extend("" for _ in range(amax - len(row)))
	lens = [max(map(strcol, col)) for col in zip(*rows)]
	print(
		"\n".join(
			"  ".join("{{{}:<{}}}".format(i, alen - (strcol(v) - len(v))) for i, (alen, v) in enumerate(zip(lens, row))).format(
				*row
			)
			for row in rows
		)
	)


# Adapted from: https://github.com/tdulcet/Table-and-Graph-Libs/blob/master/python/graphs.py
def output_unit(number, scale=SCALE.IEC_I):
	"""Return a human-readable scaled representation of a number."""
	scale_base = 1000 if scale == SCALE.SI else 1024

	power = 0
	while abs(number) >= scale_base:
		power += 1
		number /= scale_base

	anumber = abs(number)
	anumber += 0.0005 if anumber < 10 else 0.005 if anumber < 100 else 0.05 if anumber < 1000 else 0.5

	if number and anumber < 1000 and power > 0:
		strm = "{:.{prec}g}".format(number, prec=sys.float_info.dig)

		length = 5 + (number < 0)
		if len(strm) > length:
			prec = 3 if anumber < 10 else 2 if anumber < 100 else 1
			strm = "{:.{prec}f}".format(number, prec=prec)
	else:
		strm = "{:.0f}".format(number)

	# "k" if power == 1 and scale == SCALE.SI else
	strm += " " + (suffix_power_char[power] if power < len(suffix_power_char) else "(error)")

	if scale == SCALE.IEC_I and power > 0:
		strm += "i"

	return strm


gmp_lib = find_library("libgmp" if sys.platform == "win32" else "gmp")
if gmp_lib:
	try:
		gmp = ctypes.CDLL(gmp_lib)
	except OSError as e:
		print("Error: Failed to load GMP library {!r}: {}: {}".format(gmp_lib, type(e).__name__, e), file=sys.stderr)
		gmp_lib = None

if gmp_lib:

	class mpz_t(ctypes.Structure):
		"""ctypes representation of GMP's internal mpz_t integer structure."""

		_fields_ = (("mp_alloc", ctypes.c_int), ("mp_size", ctypes.c_int), ("mp_d", ctypes.POINTER(ctypes.c_ulong)))

	gmp.__gmpz_init.argtypes = (ctypes.POINTER(mpz_t),)
	# gmp.__gmpz_init.restype = None

	gmp.__gmpz_sizeinbase.argtypes = (ctypes.POINTER(mpz_t), ctypes.c_int)
	gmp.__gmpz_sizeinbase.restype = ctypes.c_size_t

	gmp.__gmpz_import.argtypes = (
		ctypes.POINTER(mpz_t),
		ctypes.c_size_t,
		ctypes.c_int,
		ctypes.c_size_t,
		ctypes.c_int,
		ctypes.c_size_t,
		ctypes.c_void_p,
	)
	# gmp.__gmpz_import.restype = None

	gmp.__gmpz_export.argtypes = (
		ctypes.c_void_p,
		ctypes.POINTER(ctypes.c_size_t),
		ctypes.c_int,
		ctypes.c_size_t,
		ctypes.c_int,
		ctypes.c_size_t,
		ctypes.POINTER(mpz_t),
	)
	gmp.__gmpz_export.restype = ctypes.c_void_p

	gmp.__gmpz_jacobi.argtypes = (ctypes.POINTER(mpz_t), ctypes.POINTER(mpz_t))
	# gmp.__gmpz_jacobi.restype = ctypes.c_int

	gmp.__gmpz_primorial_ui.argtypes = (ctypes.POINTER(mpz_t), ctypes.c_ulong)
	# gmp.__gmpz_primorial_ui.restype = None

	gmp.__gmpz_mul.argtypes = (ctypes.POINTER(mpz_t), ctypes.POINTER(mpz_t), ctypes.POINTER(mpz_t))
	# gmp.__gmpz_mul.restype = None

	gmp.__gmpz_clear.argtypes = (ctypes.POINTER(mpz_t),)
	# gmp.__gmpz_clear.restype = None

	def mpz_import(value, mpz):
		"""Import a Python integer into an initialized GMP mpz_t value."""
		abytes = value.to_bytes((value.bit_length() + 7) >> 3, "little")
		gmp.__gmpz_import(ctypes.byref(mpz), 1, -1, len(abytes), -1, 0, abytes)

	def mpz_export(mpz):
		"""Return a Python integer exported from a GMP mpz_t value."""
		size = (gmp.__gmpz_sizeinbase(mpz, 2) + 7) >> 3
		buffer = ctypes.create_string_buffer(size)
		gmp.__gmpz_export(ctypes.byref(buffer), None, -1, size, -1, 0, ctypes.byref(mpz))
		return int.from_bytes(buffer, "little")

	def jacobi(a, n):
		"""Return the Jacobi symbol (a/n) using GMP."""
		a_mpz = mpz_t()
		n_mpz = mpz_t()

		gmp.__gmpz_init(ctypes.byref(a_mpz))
		gmp.__gmpz_init(ctypes.byref(n_mpz))

		try:
			a %= n
			mpz_import(a, a_mpz)
			mpz_import(n, n_mpz)

			return gmp.__gmpz_jacobi(ctypes.byref(a_mpz), ctypes.byref(n_mpz))
		finally:
			gmp.__gmpz_clear(ctypes.byref(a_mpz))
			gmp.__gmpz_clear(ctypes.byref(n_mpz))

	def pm1_stage1_exponent(b1):
		"""Return lcm(1, ..., B1), the P-1 stage-1 exponent, using GMP."""
		exponent = mpz_t()
		tmp = mpz_t()

		gmp.__gmpz_init(ctypes.byref(exponent))
		gmp.__gmpz_init(ctypes.byref(tmp))

		try:
			mpz_import(1, exponent)

			for k in range(1, b1.bit_length()):
				gmp.__gmpz_primorial_ui(ctypes.byref(tmp), integer_root(b1, k))
				gmp.__gmpz_mul(ctypes.byref(exponent), ctypes.byref(exponent), ctypes.byref(tmp))

			return mpz_export(exponent)
		finally:
			gmp.__gmpz_clear(ctypes.byref(exponent))
			gmp.__gmpz_clear(ctypes.byref(tmp))

else:
	# Adapted from: https://rosettacode.org/wiki/Jacobi_symbol#Python
	def jacobi(a, n):
		"""Return the Jacobi symbol (a/n) using the pure-Python fallback."""
		if n <= 0:
			msg = "'n' must be a positive integer."
			raise ValueError(msg)
		if not n & 1:
			msg = "'n' must be odd."
			raise ValueError(msg)
		a %= n
		result = 1
		while a:
			while not a & 1:
				a >>= 1
				if n & 7 in {3, 5}:
					result = -result
			a, n = n, a
			if a & 3 == n & 3 == 3:
				result = -result
			a %= n
		return result if n == 1 else 0

	def pm1_stage1_exponent(b1):
		"""Return lcm(1, ..., B1), the P-1 stage-1 exponent, using Python integers."""
		size = (b1 - 1) >> 1
		sieve = bytearray((1,)) * size
		for i in range(isqrt(size) + 1):
			if sieve[i]:
				prime = 3 + (i << 1)
				j = (prime * prime - 3) >> 1
				sieve[j:size:prime] = bytes(len(range(j, size, prime)))

		powers = [1 << (b1.bit_length() - 1)]
		for i in range(size):
			if sieve[i]:
				prime = power = 3 + (i << 1)
				while power * prime <= b1:
					power *= prime
				powers.append(power)

		# smooth = prod(powers)
		while len(powers) > 1:
			powers = [powers[i] * powers[i + 1] if i + 1 < len(powers) else powers[i] for i in range(0, len(powers), 2)]
		(smooth,) = powers

		return smooth


# https://en.wikipedia.org/wiki/Miller%E2%80%93Rabin_primality_test#Testing_against_small_sets_of_bases
# https://oeis.org/A006945
PRIME_BASES = (
	(1, 2047),
	(2, 1373653),
	(3, 25326001),
	(4, 3215031751),
	(5, 2152302898747),
	(6, 3474749660383),
	(7, 341550071728321),
	(9, 3825123056546413051),
	(12, 318665857834031151167461),
	(13, 3317044064679887385961981),
	# Propositions only
	# https://www.ams.org/journals/mcom/2007-76-260/S0025-5718-07-01977-1/S0025-5718-07-01977-1.pdf
	# (14, 6003094289670105800312596501),
	# (15, 59276361075595573263446330101),
	# (16, 564132928021909221014087501701),
	# (18, 1543267864443420616877677640751301),
)


def primes(limit):
	"""Return all primes up to the specified inclusive limit."""
	if not limit & 1:
		limit -= 1
	size = (limit - 1) >> 1
	sieve = bytearray((1,)) * size
	for i in range(isqrt(size) + 1):
		if sieve[i]:
			p = 3 + (i << 1)
			j = (p * p - 3) >> 1
			sieve[j:size:p] = bytes(len(range(j, size, p)))

	return array("H", chain((2,), (3 + (i << 1) for i in range(size) if sieve[i])))


PRIMES = memoryview(primes(3671))
BASES = PRIMES[: PRIME_BASES[-1][0]]


def miller_rabin(n, nm1, a, d, s):
	"""Return whether n is composite according to the Miller-Rabin test for base a."""
	x = pow(a, d, n)

	if x in {1, nm1}:
		return False

	for _ in range(1, s):
		x = pow(x, 2, n)

		if x == nm1:
			return False
		if x == 1:
			return True

	return True


def is_prime(n):
	"""Return whether n is prime using trial division and Miller-Rabin testing."""
	if n < 2:
		return False
	for p in BASES:
		if n == p:
			return True
		if not n % p:
			return False

	nm1 = n - 1
	r = (nm1 & -nm1).bit_length() - 1
	d = nm1 >> r

	for i, num in PRIME_BASES:
		if n < num:
			bases = BASES[:i]
			break
	else:
		bases = PRIMES[: n.bit_length() >> 1]

	return not any(miller_rabin(n, nm1, a, d, r) for a in bases)


def next_prime(p):
	"""Return the smallest prime strictly greater than p."""
	if p < PRIMES[-1]:
		return PRIMES[bisect.bisect_right(PRIMES, p)]

	q = (p + 1 - 11) // 210
	n = 11 + q * 210

	steps = bytes((2, 4, 2, 4, 6, 2, 6, 4, 2, 4, 6, 6, 2, 6, 4, 2, 6, 4, 6, 8, 4, 2, 4, 2, 4, 8, 6, 4, 6, 2, 4, 6, 2, 6, 6, 4, 2, 4, 6, 2, 6, 4, 2, 4, 2, 10, 2, 10))  # fmt: skip

	while True:
		for s in steps:
			if n > p and is_prime(n):
				return n
			n += s


def jacobi_test_residue(wu, modulus, residue, expected, filename):
	"""Compute, record, and log a Jacobi residue check for a work unit."""
	logging.debug("%r: Performing Jacobi Error Check, this may take a while…", filename)
	start = time.perf_counter()
	wu.jacobi_expected = expected
	wu.jacobi = jacobi(residue, modulus)
	end = time.perf_counter()
	logging.info(
		"%r: Jacobi: %s (%s), Time: %.1f ms",
		filename,
		wu.jacobi,
		"Passed" if wu.jacobi == wu.jacobi_expected else "Failed",
		(end - start) * 1000,
	)
	# return wu.jacobi


def jacobi_test_ll(wu, p, words, filename):
	"""Perform and record the Lucas-Lehmer Jacobi check for a checkpoint residue."""
	return jacobi_test_residue(wu, (1 << p) - 1, words - 2, 1 if not wu.counter else -1, filename)


def jacobi_test_pp1(wu, modulus, V, filename):
	"""Perform and record the P+1 Jacobi check for a checkpoint value."""
	logging.debug("%r: Performing Jacobi Error Check, this may take a while…", filename)
	start = time.perf_counter()
	actual = jacobi(V - 2, modulus) * jacobi(V + 2, modulus)
	expected = 0 if actual == 0 else jacobi(wu.numerator * wu.numerator - 4 * wu.denominator * wu.denominator, modulus)
	wu.jacobi_expected = expected
	wu.jacobi = actual
	end = time.perf_counter()
	logging.info(
		"%r: Jacobi: %s (%s), Time: %.1f ms",
		filename,
		wu.jacobi,
		"Passed" if wu.jacobi == wu.jacobi_expected else "Failed",
		(end - start) * 1000,
	)
	# return wu.jacobi


def pm1_stage1_bits_estimate(exponent, b1, multiplier=1, block=1):
	"""Estimate P-1 stage-1 exponent bits without constructing the full exponent."""
	bits = int(b1 / math.log(2) + math.log2(multiplier * exponent)) + 1
	if block > 1:
		bits += (-bits) % block
	return bits


def pm1_prefix_jacobi(p, b1, multiplier, bits_done, block=1, base_jacobi=-1):
	"""Return the Jacobi contribution of the completed prefix of a P-1 stage-1 exponent."""
	if bits_done <= 0:
		return 1
	if not base_jacobi:
		return 0

	exponent = multiplier * p * pm1_stage1_exponent(b1)
	bits = exponent.bit_length()
	if block > 1:
		exponent <<= (-bits) % block
	bit = exponent.bit_length() - bits_done
	return base_jacobi if bit >= 0 and exponent >> bit & 1 else 1


def rotr(value, count, p, n):
	"""Rotate a p-bit integer right by count bits."""
	return (value >> count) | (value << (p - count) & n)


def unpack(aformat, file, noraise=False):
	"""Read and unpack binary data from a file using the specified struct format."""
	size = struct.calcsize(aformat)
	buffer = file.read(size)
	if len(buffer) != size:
		if noraise and not buffer:
			return None
		raise EOFError
	return struct.unpack(aformat, buffer)


def read_value_prime95(file, aformat, asum):
	"""Read one Prime95 value and add its integer value to the running checksum."""
	result = unpack(aformat, file)
	if args.check:
		for char, val in zip(aformat[1:], result):
			if char in {"i", "I"}:
				asum += val
			elif char == "Q":
				asum += (val >> 32) + val
			elif char == "d":
				asum += int(val) & 0xFFFFFFFF
	return result, asum


def read_array_prime95(file, size, asum):
	"""Read a Prime95 byte array and add its 32-bit words to the running checksum."""
	buffer = file.read(size)
	if len(buffer) != size:
		raise EOFError
	if args.check:
		asum += sum(buffer)
	return buffer, asum


def read_residue_prime95(file, asum):
	"""Read a Prime95 residue array and add its 32-bit words to the running checksum."""
	(alen,), asum = read_value_prime95(file, "<I", asum)

	aformat = "<{}I".format(alen)
	size = struct.calcsize(aformat)
	buffer = file.read(size)
	if len(buffer) != size:
		raise EOFError
	if args.check:
		# result = array("I", buffer)
		result = struct.unpack(aformat, buffer)
		asum += alen
		asum += sum(result)
	return buffer, asum


def parse_work_unit_prime95(filename):
	"""Parse a Prime95/MPrime save file into a work-unit status record."""
	wu = work_unit()

	try:
		with open(filename, "rb") as f:
			magicnum, wu.version, k, wu.b, wu.n, wu.c, stage, pct_complete, filesum = unpack("<IIdIIi10sxxdI", f)
			wu.k = int(k)

			wu.stage = stage.rstrip(b"\0").decode()
			wu.pct_complete = max(0, min(1, pct_complete))

			if args.check or args.jacobi:
				bit_len = math.ceil(math.log2(wu.k) + wu.n * math.log2(wu.b))

			asum = 0

			if magicnum == CERT_MAGICNUM:
				if wu.version != CERT_VERSION:
					logging.error("Cert savefile with unsupported version = %s", wu.version)
					return None

				wu.work_type = WORK_CERT

				(wu.error_count, wu.counter, wu.shift_count), asum = read_value_prime95(f, "<III", asum)

				if args.check:
					residue, asum = read_residue_prime95(f, asum)
					residue = rotr(int.from_bytes(residue, "little"), wu.shift_count, bit_len, (1 << bit_len) - 1)
					wu.res64 = "{:016X}".format(residue & 0xFFFFFFFFFFFFFFFF)
					wu.res2048 = "{:0512X}".format(residue & (1 << 2048) - 1)
			elif magicnum == FACTOR_MAGICNUM:
				if wu.version != FACTOR_VERSION:
					logging.error("Factor with unsupported version = %s", wu.version)
					return None

				wu.work_type = WORK_FACTOR

				wu.factor_found, wu.bits, wu.apass, _fachsw, _facmsw, _endpthi, _endptlo = unpack("<IIIIIII", f)
			elif magicnum == LL_MAGICNUM:
				if wu.version != LL_VERSION:
					logging.error("LL savefile with unsupported version = %s", wu.version)
					return None

				wu.work_type = WORK_TEST

				(wu.error_count, wu.counter, wu.shift_count), asum = read_value_prime95(f, "<III", asum)

				if args.check or args.jacobi:
					residue, asum = read_residue_prime95(f, asum)
					residue = rotr(int.from_bytes(residue, "little"), wu.shift_count, bit_len, (1 << bit_len) - 1)
					wu.res64 = "{:016X}".format(residue & 0xFFFFFFFFFFFFFFFF)
					wu.res2048 = "{:0512X}".format(residue & (1 << 2048) - 1)
				if args.jacobi:
					futures.append(executor.submit(jacobi_test_ll, wu, wu.n, residue, filename))
			elif magicnum == PRP_MAGICNUM:
				if not 1 <= wu.version <= PRP_VERSION:
					logging.error("PRP savefile with unsupported version = %s", wu.version)
					return None

				wu.work_type = WORK_PRP

				(wu.error_count, wu.counter), asum = read_value_prime95(f, "<II", asum)

				if wu.version >= 2:
					(wu.prp_base, wu.shift_count, _two_power_opt), asum = read_value_prime95(f, "<III", asum)
				else:
					wu.prp_base = 3
					wu.shift_count = 0

				if wu.version >= 3:
					(
						(
							wu.residue_type,
							_error_check_type,
							wu.state,
							_alt_shift_count,
							wu.L,
							_start_counter,
							_next_mul_counter,
							_end_counter,
						),
						asum,
					) = read_value_prime95(f, "<IIIIIIII", asum)
				else:
					wu.state = PRP_STATE_NORMAL

				if wu.version >= 5:
					(wu.proof_power, _hashlen, wu.isProbablePrime, _have_res2048), asum = read_value_prime95(f, "<IIII", asum)
					res2048, asum = read_array_prime95(f, 512, asum)
					wu.res2048 = res2048.rstrip(b"\0").decode()
					res64, asum = read_array_prime95(f, 16, asum)
					wu.res64 = res64.rstrip(b"\0").decode()
				else:
					wu.proof_power = 0

				if wu.version >= 6:
					(wu.proof_power_mult, _md5_residues), asum = read_value_prime95(f, "<II", asum)
				else:
					wu.proof_power_mult = 1

				if wu.version >= 7:
					(wu.proof_version,), asum = read_value_prime95(f, "<I", asum)
				else:
					wu.proof_version = 1

				if args.check:
					residue, asum = read_residue_prime95(f, asum)
					residue = rotr(int.from_bytes(residue, "little"), wu.shift_count, bit_len, (1 << bit_len) - 1)
					ares64 = residue & 0xFFFFFFFFFFFFFFFF
					if wu.res64:
						res64 = int(res64, 16)
						if res64 != ares64:
							logging.error("Res64 error. Expected %X, actual %X.", res64, ares64)
					else:
						wu.res64 = "{:016X}".format(ares64)
					ares2048 = residue & (1 << 2048) - 1
					if wu.res2048:
						res2048 = int(res2048, 16)
						if res2048 != ares2048:
							logging.error("Res2048 error. Expected %X, actual %X.", res2048, ares2048)
					else:
						wu.res2048 = "{:0512X}".format(ares2048)

					if wu.version == 3 and wu.state == PRP_STATE_GERB_START_BLOCK:
						_alt_shift_count = wu.shift_count
					elif wu.state not in {PRP_STATE_NORMAL, PRP_STATE_GERB_MID_BLOCK, PRP_STATE_GERB_MID_BLOCK_MULT}:
						_alt_residue, asum = read_residue_prime95(f, asum)
						# _alt_residue = int.from_bytes(_alt_residue, "little")

					if wu.state not in {
						PRP_STATE_NORMAL,
						PRP_STATE_DCHK_PASS1,
						PRP_STATE_DCHK_PASS2,
						PRP_STATE_GERB_START_BLOCK,
						PRP_STATE_GERB_FINAL_MULT,
					}:
						_u0, asum = read_residue_prime95(f, asum)

					if wu.state not in {PRP_STATE_NORMAL, PRP_STATE_DCHK_PASS1, PRP_STATE_DCHK_PASS2, PRP_STATE_GERB_START_BLOCK}:
						_d, asum = read_residue_prime95(f, asum)
			elif magicnum == ECM_MAGICNUM:
				if not 1 <= wu.version <= ECM_VERSION:
					logging.error("ECM savefile with unsupported version = %s", wu.version)
					return None

				wu.work_type = WORK_ECM

				if wu.version == 1:  # 25 - 30.6
					(wu.state, wu.curve), asum = read_value_prime95(f, "<II", asum)

					(wu.sigma,) = unpack("<d", f)

					(wu.B, wu.stage1_prime, _C_processed), asum = read_value_prime95(f, "<QQQ", asum)

					wu.sigma_type = 1

					if args.check:
						_x, asum = read_residue_prime95(f, asum)

						_z, asum = read_residue_prime95(f, asum)
				else:
					(wu.curve,), asum = read_value_prime95(f, "<I", asum)

					(_average_B2,) = unpack("<Q", f)

					(wu.state,), asum = read_value_prime95(f, "<I", asum)

					(wu.sigma,) = unpack("<d" if wu.version < 5 else "<Q", f)

					(wu.B, wu.C), asum = read_value_prime95(f, "<QQ", asum)

					if wu.version < 6:
						wu.sigma_type = 1
						montg_stage1 = True
					else:
						(wu.sigma_type, montg_stage1), asum = read_value_prime95(f, "<II", asum)

					if wu.version <= 3:
						if wu.state == ECM_STATE_STAGE1:
							(wu.stage1_prime,), asum = read_value_prime95(f, "<Q", asum)
						elif wu.state == ECM_STATE_MIDSTAGE:
							pass
						elif wu.state == ECM_STATE_STAGE2:
							(
								(
									_stage2_numvals,
									totrels,
									wu.D,
									_E,
									_TWO_FFT_STAGE2,
									_pool_type,
									_first_relocatable,
									_last_relocatable,
									wu.B2_start,
									_C_done,
									numDsections,
									Dsection,
								),
								asum,
							) = read_value_prime95(f, "<IIIIIIQQQQQQ", asum)
							if wu.version == 2:
								(bitarraymaxDsections, bitarrayfirstDsection), asum = read_value_prime95(f, "<QQ", asum)

								bitarray_numDsections = min(numDsections - bitarrayfirstDsection, bitarraymaxDsections)
								bitarray_len = -((bitarray_numDsections * totrels) // -8)
								bitarray_start = ((Dsection - bitarrayfirstDsection) * totrels) // 8
								_bitarray, asum = read_array_prime95(f, bitarray_len - bitarray_start, asum)
							else:
								(_max_pairmap_Dsections, _relp), asum = read_value_prime95(f, "<QI", asum)

								_relp_sets, asum = read_array_prime95(f, 32 * 2, asum)

								(pairmap_size,), asum = read_value_prime95(f, "<Q", asum)

								_pairmap, asum = read_array_prime95(f, pairmap_size, asum)
						elif wu.state == ECM_STATE_GCD:
							pass

						if args.check:
							_x, asum = read_residue_prime95(f, asum)

							_z, asum = read_residue_prime95(f, asum)
					else:
						if wu.state == ECM_STATE_STAGE1:
							if montg_stage1:
								(wu.stage1_prime,), asum = read_value_prime95(f, "<Q", asum)

								if args.check:
									_x, asum = read_residue_prime95(f, asum)

									_z, asum = read_residue_prime95(f, asum)
							else:
								(_stage1_start_prime, _stage1_exp_buffer_size, _stage1_bitnum, _NAF_dictionary_size), asum = (
									read_value_prime95(f, "<QIII", asum)
								)

								if args.check:
									_x, asum = read_residue_prime95(f, asum)

									_y, asum = read_residue_prime95(f, asum)

									_x, asum = read_residue_prime95(f, asum)

									_y, asum = read_residue_prime95(f, asum)

									_z, asum = read_residue_prime95(f, asum)
						elif wu.state == ECM_STATE_MIDSTAGE:
							if args.check:
								_Qx_binary, asum = read_residue_prime95(f, asum)

								(tmp,), asum = read_value_prime95(f, "<i", asum)

								if tmp:
									_Qz_binary, asum = read_residue_prime95(f, asum)

								(tmp,), asum = read_value_prime95(f, "<i", asum)

								if tmp:
									_gg_binary, asum = read_residue_prime95(f, asum)
						elif wu.state == ECM_STATE_STAGE2:
							(stage2_type,), asum = read_value_prime95(f, "<i", asum)

							if stage2_type != ECM_STAGE2_POLYMULT:
								(
									(
										_stage2_numvals,
										totrels,
										wu.D,
										_E,
										_TWO_FFT_STAGE2,
										_pool_type,
										_first_relocatable,
										_last_relocatable,
										wu.B2_start,
										_C_done,
										numDsections,
										Dsection,
										_max_pairmap_Dsections,
										_relp,
									),
									asum,
								) = read_value_prime95(f, "<QIIIiiQQQQQQQi", asum)

								_relp_sets, asum = read_array_prime95(f, 32 * 2, asum)

								(pairmap_size,), asum = read_value_prime95(f, "<Q", asum)

								_pairmap, asum = read_array_prime95(f, pairmap_size, asum)

								if args.check:
									_Qx_binary, asum = read_residue_prime95(f, asum)

									_gg_binary, asum = read_residue_prime95(f, asum)
							else:
								(_required_missing, _C_done), asum = read_value_prime95(f, "<iQ", asum)

								if args.check:
									_Qx_binary, asum = read_residue_prime95(f, asum)

									(tmp,), asum = read_value_prime95(f, "<i", asum)

									if tmp:
										_gg_binary, asum = read_residue_prime95(f, asum)
						elif wu.state == ECM_STATE_GCD:
							if args.check:
								_gg, asum = read_residue_prime95(f, asum)
			elif magicnum == PM1_MAGICNUM:
				if not 1 <= wu.version <= PM1_VERSION:
					logging.error("P-1 savefile with unsupported version = %s", wu.version)
					return None

				wu.work_type = WORK_PMINUS1

				if wu.version < 4:  # Version 25 through 30.3 save file
					(state,), asum = read_value_prime95(f, "<I", asum)

					if wu.version == 2:
						max_stage0_prime = 13333333
					else:
						(max_stage0_prime,), asum = read_value_prime95(f, "<I", asum)

					(
						(
							wu.B_done,
							wu.interim_B,
							wu.C_done,
							_C_start,
							wu.interim_C,
							processed,
							wu.D,
							wu.E,
							_rels_done,
							bitarray_len,
						),
						asum,
					) = read_value_prime95(f, "<QQQQQQIIII", asum)
					if bitarray_len:
						_bitarray, asum = read_array_prime95(f, bitarray_len, asum)

					(_bitarray_first_number, _pairs_set, _pairs_done), asum = read_value_prime95(f, "<QII", asum)

					if state == 3:
						wu.state = PM1_STATE_STAGE0
						wu.stage0_bitnum = processed
					elif state == 0:
						wu.state = PM1_STATE_STAGE1
						wu.stage1_prime = processed
					elif state == 1:
						wu.state = PM1_STATE_STAGE2
					elif state == 2:
						wu.state = PM1_STATE_DONE

					if args.check or args.jacobi:
						x, asum = read_residue_prime95(f, asum)

					if args.check and state == 1:
						_gg, asum = read_residue_prime95(f, asum)
				else:  # 4 <= version <= 7  # 30.4 to 30.7
					(wu.state,), asum = read_value_prime95(f, "<i", asum)

					if wu.state == PM1_STATE_STAGE0:
						(wu.interim_B, max_stage0_prime, wu.stage0_bitnum), asum = read_value_prime95(
							f, "<Q" + ("II" if wu.version <= 5 else "QQ"), asum
						)
					elif wu.state == PM1_STATE_STAGE1:
						(wu.B_done, wu.interim_B, wu.stage1_prime), asum = read_value_prime95(f, "<QQQ", asum)
					elif wu.state == PM1_STATE_MIDSTAGE:
						(wu.B_done, wu.C_done), asum = read_value_prime95(f, "<QQ", asum)
					elif wu.state == PM1_STATE_STAGE2:
						if wu.version <= 6:
							(wu.B_done, wu.C_done, wu.interim_C, _stage2_numvals, _totrels, wu.D), asum = read_value_prime95(
								f, "<QQQIII", asum
							)

							if wu.version == 4:
								(wu.E,), asum = read_value_prime95(f, "<I", asum)

							(_first_relocatable, _last_relocatable, wu.B2_start, _numDsections, _Dsection), asum = (
								read_value_prime95(f, "<QQQQQ", asum)
							)

							if wu.version == 4:
								(bitarraymaxDsections, bitarrayfirstDsection), asum = read_value_prime95(f, "<QQ", asum)

								bitarray_numDsections = min(numDsections - bitarrayfirstDsection, bitarraymaxDsections)
								bitarray_len = -((bitarray_numDsections * totrels) // -8)
								bitarray_start = ((Dsection - bitarrayfirstDsection) * totrels) // 8
								_bitarray, asum = read_array_prime95(f, bitarray_len - bitarray_start, asum)
							else:
								(_max_pairmap_Dsections, _relp), asum = read_value_prime95(f, "<QI", asum)

								_relp_sets, asum = read_array_prime95(f, 32 * 2, asum)

								(pairmap_size,), asum = read_value_prime95(f, "<Q", asum)

								_pairmap, asum = read_array_prime95(f, pairmap_size, asum)
						else:
							(
								(
									wu.B_done,
									wu.C_done,
									wu.interim_C,
									stage2_type,
									wu.D,
									_numrels,
									wu.B2_start,
									_numDsections,
									_Dsection,
									_first_relocatable,
									_last_relocatable,
								),
								asum,
							) = read_value_prime95(f, "<QQQiiiQQQQQ", asum)

							if stage2_type == PM1_STAGE2_PAIRING:
								(_stage2_numvals, _totrels, _max_pairmap_Dsections, _relp), asum = read_value_prime95(
									f, "<iiQi", asum
								)

								_relp_sets, asum = read_array_prime95(f, 32 * 2, asum)

								(pairmap_size,), asum = read_value_prime95(f, "<Q", asum)

								_pairmap, asum = read_array_prime95(f, pairmap_size, asum)
							else:
								if wu.version > 7:
									(_required_missing,), asum = read_value_prime95(f, "<i", asum)
					elif wu.state in {PM1_STATE_GCD, PM1_STATE_DONE}:
						(wu.B_done, wu.C_done), asum = read_value_prime95(f, "<QQ", asum)

					if args.check or args.jacobi:
						if wu.version == 4:
							have_x = True
						else:
							(have_x,), asum = read_value_prime95(f, "<i", asum)
						if have_x:
							x, asum = read_residue_prime95(f, asum)

					if args.check:
						if wu.version >= 5 and PM1_STATE_MIDSTAGE <= wu.state <= PM1_STATE_STAGE2:
							_invx, asum = read_residue_prime95(f, asum)

						if PM1_STATE_MIDSTAGE <= wu.state <= PM1_STATE_GCD:
							if wu.version == 4:
								have_gg = True
							else:
								(have_gg,), asum = read_value_prime95(f, "<i", asum)
							if have_gg:
								_gg, asum = read_residue_prime95(f, asum)

				if args.jacobi:
					modulus = wu.k * wu.b**wu.n + wu.c
					if modulus > 0 and modulus & 1:
						residue = int.from_bytes(x, "little")
						base_symbol = jacobi(3 if wu.b != 3 else 5, modulus)
						expected = 0 if not base_symbol else 1
						if wu.state == PM1_STATE_STAGE0:
							if wu.stage0_bitnum == 0:
								expected = base_symbol
							elif wu.version >= 2 and wu.interim_B <= max_stage0_prime:
								expected = pm1_prefix_jacobi(wu.n, wu.interim_B, 2, wu.stage0_bitnum + 1, base_jacobi=base_symbol)
							else:
								expected = None
						if expected is not None:
							futures.append(executor.submit(jacobi_test_residue, wu, modulus, residue, expected, filename))
			elif magicnum == PP1_MAGICNUM:
				if not 1 <= wu.version <= PP1_VERSION:
					logging.error("P+1 savefile with unsupported version = %s", wu.version)
					return None

				wu.work_type = WORK_PPLUS1

				(wu.state, wu.numerator, wu.denominator), asum = read_value_prime95(f, "<iii", asum)

				if wu.state == PP1_STATE_STAGE1:
					(wu.B_done, wu.interim_B, wu.stage1_prime), asum = read_value_prime95(f, "<QQQ", asum)
				elif wu.state == PP1_STATE_MIDSTAGE:
					(wu.B_done, wu.C_done), asum = read_value_prime95(f, "<QQ", asum)
				elif wu.state == PP1_STATE_STAGE2:
					(
						(
							wu.B_done,
							wu.C_done,
							wu.interim_C,
							_stage2_numvals,
							totrels,
							_D,
							_first_relocatable,
							_last_relocatable,
							wu.B2_start,
							numDsections,
							Dsection,
						),
						asum,
					) = read_value_prime95(f, "<QQQiiiQQQQQ", asum)
					if wu.version == 1:
						(bitarraymaxDsections, bitarrayfirstDsection), asum = read_value_prime95(f, "<QQ", asum)

						bitarray_numDsections = min(numDsections - bitarrayfirstDsection, bitarraymaxDsections)
						bitarray_len = -((bitarray_numDsections * totrels) // -8)
						bitarray_start = ((Dsection - bitarrayfirstDsection) * totrels) // 8
						_bitarray, asum = read_array_prime95(f, bitarray_len - bitarray_start, asum)
					else:
						(_max_pairmap_Dsections, _relp), asum = read_value_prime95(f, "<Qi", asum)

						_relp_sets, asum = read_array_prime95(f, 32 * 2, asum)

						(pairmap_size,), asum = read_value_prime95(f, "<Q", asum)

						_pairmap, asum = read_array_prime95(f, pairmap_size, asum)
				elif wu.state in {PP1_STATE_GCD, PP1_STATE_DONE}:
					(wu.B_done, wu.C_done), asum = read_value_prime95(f, "<QQ", asum)

				if args.check or args.jacobi:
					V, asum = read_residue_prime95(f, asum)

				if args.jacobi:
					modulus = wu.k * wu.b**wu.n + wu.c
					if modulus > 0 and modulus & 1:
						residue = int.from_bytes(V, "little")
						futures.append(executor.submit(jacobi_test_pp1, wu, modulus, residue, filename))

				if args.check and PP1_STATE_MIDSTAGE <= wu.state <= PP1_STATE_GCD:
					if wu.version == 4:  # Prime95/MPrime bug
						have_gg = True
					else:
						(have_gg,), asum = read_value_prime95(f, "<i", asum)
					if have_gg:
						_gg, asum = read_residue_prime95(f, asum)
			else:
				logging.error("savefile with unknown magicnum = %#x", magicnum)
				return None

			if args.check and f.read():
				return None

			asum &= 0xFFFFFFFF

			if args.check and filesum != asum:
				logging.error("Checksum error. Got %X, expected %X.", filesum, asum)
	except EOFError:
		return None
	except OSError:
		logging.exception("Failed to read the %r file.", filename)
		return None

	return wu


def read_residue_mlucas(file, nbytes, filename, check=False):
	"""Read an Mlucas residue payload and optionally verify its stored checksum residues."""
	residue = None
	if args.check or check:
		buffer = file.read(nbytes)
		if len(buffer) != nbytes:
			raise EOFError
		residue = int.from_bytes(buffer, "little")
	else:
		file.seek(nbytes, 1)  # os.SEEK_CUR

	res64, res35m1, res36m1 = unpack("<Q5s5s", file)
	res35m1 = int.from_bytes(res35m1, "little")
	res36m1 = int.from_bytes(res36m1, "little")
	# print("{:016X}".format(res64), "{:010X}".format(res35m1), "{:010X}".format(res36m1))
	if args.check:
		ares64 = residue & 0xFFFFFFFFFFFFFFFF
		if res64 != ares64:
			logging.error("%r: Res64 checksum error. Expected %X, got %X.", filename, res64, ares64)
		ares35m1 = residue % 0x7FFFFFFFF
		if res35m1 != ares35m1:
			logging.error("%r: Res35m1 checksum error. Expected %s, got %s.", filename, res35m1, ares35m1)
		ares36m1 = residue % 0xFFFFFFFFF
		if res36m1 != ares36m1:
			logging.error("%r: Res36m1 checksum error. Expected %s, got %s.", filename, res36m1, ares36m1)
		# print("{:016X}".format(ares64), "{:010X}".format(ares35m1), "{:010X}".format(ares36m1))
	return residue, res64, res35m1, res36m1


def parse_work_unit_mlucas_s1_prod(filename, exponent):
	"""Parse an Mlucas P-1 stage-1 product file into a work-unit status record."""
	wu = work_unit()

	try:
		with open(filename, "rb") as f:
			t, m, b1, nbits = unpack("<BBII", f)

			nbytes = (nbits + 7) >> 3
			nlimbs = (nbytes + 7) >> 3

			residue = None
			if args.check or args.jacobi:
				buffer = f.read(nbytes)
				if len(buffer) != nbytes:
					raise EOFError

				residue = int.from_bytes(buffer, "little")
				ares64 = sum(struct.unpack("<{}Q".format(nlimbs), buffer.ljust(nlimbs << 3, b"\0"))) & 0xFFFFFFFFFFFFFFFF
			else:
				f.seek(nbytes, 1)  # os.SEEK_CUR

			(res64,) = unpack("<Q", f)

			if args.check and res64 != ares64:
				logging.error("%r: Res64 checksum error. Expected %X, got %X.", filename, res64, ares64)

			if t == TEST_TYPE_PM1:
				wu.work_type = WORK_PMINUS1

				wu.state = PM1_STATE_STAGE1
				wu.interim_B = b1

				wu.stage = "S1"
				wu.pct_complete = None
			else:
				logging.error("savefile with unknown TEST_TYPE = %s", t)
				return None

			if m == MODULUS_TYPE_MERSENNE:
				wu.n = exponent
			elif m == MODULUS_TYPE_FERMAT:
				wu.n = 1 << exponent
				wu.c = 1
			else:
				logging.error("savefile with unknown MODULUS_TYPE = %s", m)
				return None

			if args.check and f.read():
				return None
	except EOFError:
		return None
	except OSError:
		logging.exception("Failed to read the %r file.", filename)
		return None

	return wu, nbits, residue


def parse_work_unit_mlucas(filename, exponent, stage):
	"""Parse an Mlucas save file into a work-unit status record."""
	wu = work_unit()

	try:
		with open(filename, "rb") as f:
			t, m, tmp = unpack("<BB8s", f)
			nsquares = int.from_bytes(tmp, "little")

			p = 1 << exponent if m == MODULUS_TYPE_FERMAT else exponent

			nbytes = (p + 7) >> 3 if m == MODULUS_TYPE_MERSENNE else (p >> 3) + 1 if m == MODULUS_TYPE_FERMAT else 0

			residue1, res64, res35m1, res36m1 = read_residue_mlucas(
				f, nbytes, filename, args.jacobi and (t == TEST_TYPE_PRIMALITY or (t == TEST_TYPE_PM1 and stage == 1))
			)

			result = unpack("<3sQ", f, True)
			kblocks = res_shift = None
			if result is not None:
				kblocks, res_shift = result
				kblocks = int.from_bytes(kblocks, "little")

			if t == TEST_TYPE_PRP or (t == TEST_TYPE_PRIMALITY and m == MODULUS_TYPE_FERMAT):
				(prp_base,) = unpack("<I", f)

				_residue2, _i1, _i2, _i3 = read_residue_mlucas(f, nbytes, filename)

				(_gcheck_shift,) = unpack("<Q", f)

			result = unpack("<II", f, True)
			nerr_roe = nerr_gcheck = None
			if result is not None:
				nerr_roe, nerr_gcheck = result

			if t == TEST_TYPE_PRIMALITY:
				if m == MODULUS_TYPE_MERSENNE:
					wu.work_type = WORK_TEST

					wu.counter = nsquares

					wu.stage = "LL"
					wu.pct_complete = nsquares / (p - 2)

					if args.jacobi:
						futures.append(executor.submit(jacobi_test_ll, wu, p, residue1, filename))
				elif m == MODULUS_TYPE_FERMAT:
					wu.work_type = WORK_PRP  # No Pépin worktype

					wu.counter = nsquares

					wu.stage = "Pépin"
					wu.pct_complete = nsquares / (p - 1)

					if args.jacobi:
						modulus = (1 << p) + 1
						base_symbol = jacobi(3, modulus)
						expected = base_symbol if not nsquares else 0 if not base_symbol else 1
						futures.append(executor.submit(jacobi_test_residue, wu, modulus, residue1, expected, filename))

				if args.check or args.jacobi:
					wu.res2048 = "{:0512X}".format(residue1 & (1 << 2048) - 1)
			elif t == TEST_TYPE_PRP:
				wu.work_type = WORK_PRP

				wu.counter = nsquares
				wu.prp_base = prp_base

				# if args.check and nsquares == p:
				#     a2 = prp_base * prp_base
				#     r = residue1 % a2
				#     if r:
				#         residue1 += (a2 - r * pow(p % a2, -1, a2) % a2) * p
				#     residue1 //= a2
				#     wu.isProbablePrime = residue1 == 1
				#     logging.debug("%s: Probable Prime: %s", filename, wu.isProbablePrime)

				wu.stage = "PRP"
				wu.pct_complete = nsquares / p

				if args.check:
					wu.res2048 = "{:0512X}".format(residue1 & (1 << 2048) - 1)
			elif t == TEST_TYPE_PM1:
				wu.work_type = WORK_PMINUS1

				if stage == 1:
					wu.state = PM1_STATE_STAGE1
					wu.counter = nsquares

					if args.jacobi:
						modulus = (1 << p) - 1 if m == MODULUS_TYPE_MERSENNE else (1 << p) + 1
						base_symbol = jacobi(3, modulus)
						expected = None
						if not nsquares:
							expected = base_symbol
						else:
							result = parse_work_unit_mlucas_s1_prod(
								os.path.join(
									os.path.dirname(filename),
									"{}{}.s1_prod".format("p" if m == MODULUS_TYPE_MERSENNE else "f", exponent),
								),
								exponent,
							)
							if result is not None:
								_, _, residue = result
								expected = 0 if not base_symbol else base_symbol if residue >> (nsquares - 1) & 1 else 1
						if expected is not None:
							futures.append(executor.submit(jacobi_test_residue, wu, modulus, residue1, expected, filename))
				elif stage == 2:
					wu.state = PM1_STATE_STAGE2
					wu.interim_C = int.from_bytes(tmp[:-1], "little")
					_psmall = int.from_bytes(tmp[-1:], "little")

				wu.stage = "S{}".format(stage)
				wu.pct_complete = None  # ?
			else:
				logging.error("savefile with unknown TEST_TYPE = %s", t)
				return None

			if m == MODULUS_TYPE_MERSENNE:
				wu.n = p
			elif m == MODULUS_TYPE_FERMAT:
				wu.n = p
				wu.c = 1
			else:
				logging.error("savefile with unknown MODULUS_TYPE = %s", m)
				return None

			wu.res64 = "{:016X}".format(res64)
			wu.res35m1 = res35m1
			wu.res36m1 = res36m1
			if kblocks is not None:
				wu.fftlen = kblocks << 10
			wu.shift_count = res_shift
			wu.nerr_roe = nerr_roe
			wu.nerr_gcheck = nerr_gcheck

			if args.check and f.read():
				return None
	except EOFError:
		return None
	except OSError:
		logging.exception("Failed to read the %r file.", filename)
		return None

	return wu


def parse_work_unit_cudalucas(filename, p):
	"""Parse a CUDALucas checkpoint into a work-unit status record."""
	wu = work_unit(WORK_TEST)
	end = (p + 31) // 32

	try:
		with open(filename, "rb") as f:
			if args.check or args.jacobi:
				size = (end + 9) * 4
				buffer = f.read(size)
				if len(buffer) != size:
					return None
				if args.check:
					chksum = checkpoint_checksum(buffer)
				with memoryview(buffer) as view:
					residue = int.from_bytes(view[: -9 * 4], "little")

			f.seek(end * 4)

			q, n, j, offset, total_time, _time_adj, _iter_adj, _, magic_number, checksum = unpack("=IIIIIIIIII", f)
			if p != q:
				logging.error("Expecting the exponent %s, but found %s", p, q)
				return None
			if magic_number:
				logging.error("savefile with unknown magic_number = %s", magic_number)
			if args.check and chksum != checksum:
				logging.error("Checksum error. Got %X, expected %X.", chksum, checksum)
			total_time <<= 15
			# time_adj <<= 15

			wu.n = q
			wu.counter = j - 1
			wu.shift_count = offset
			wu.fftlen = n
			wu.total_time = total_time

			wu.stage = "LL"
			wu.pct_complete = wu.counter / (q - 2)

			if args.check or args.jacobi:
				residue = rotr(residue, offset, q, (1 << q) - 1)
				wu.res64 = "{:016X}".format(residue & 0xFFFFFFFFFFFFFFFF)
				wu.res2048 = "{:0512X}".format(residue & (1 << 2048) - 1)
			if args.jacobi:
				futures.append(executor.submit(jacobi_test_ll, wu, q, residue, filename))

			if args.check and f.read():
				return None
	except EOFError:
		return None
	except OSError:
		logging.exception("Failed to read the %r file.", filename)
		return None

	return wu


def parse_work_unit_cudapm1(filename, p):
	"""Parse a CUDAPm1 checkpoint into a work-unit status record."""
	wu = work_unit(WORK_PMINUS1)
	end = (p + 31) // 32

	try:
		with open(filename, "rb") as f:
			if args.jacobi:
				buffer = f.read(end * 4)
				if len(buffer) != end * 4:
					return None
				residue = int.from_bytes(buffer, "little")
			else:
				f.seek(end * 4)

			(
				q,
				n,
				j,
				stage,
				time,
				b1,
				_,
				_,
				_,
				_,
				b2,
				d,
				e,
				_nrp,
				_m,
				_k,
				_t,
				itran_done1,
				itran_done2,
				ptran_done,
				itime,
				ptime,
				_,
				_,
				_,
			) = unpack("=IIIIIIIIIIIIIIIIIIIIIIIII", f)
			if p != q:
				logging.error("Expecting the exponent %s, but found %s", p, q)
				return None

			wu.pct_complete = None  # ?

			if not b2:
				wu.state = PM1_STATE_STAGE1
				wu.counter = j
				wu.total_time = time * 1000 * 1000
				wu.stage = "S1"
				if stage == 2:
					wu.pct_complete = 1.0
				else:
					wu.pct_complete = (j - 1) / pm1_stage1_bits_estimate(q, b1, 2)

				if args.jacobi:
					expected = pm1_prefix_jacobi(q, b1, 2, j - 1) if stage == 1 else 1
					if expected is not None:
						futures.append(executor.submit(jacobi_test_residue, wu, (1 << q) - 1, residue, expected, filename))
			else:
				wu.state = PM1_STATE_STAGE2
				wu.counter = itran_done1 + itran_done2 + ptran_done
				wu.C_done = b2
				wu.E = e
				wu.D = d
				wu.total_time = (itime + ptime) * 1000 * 1000
				wu.stage = "S2"

			wu.n = q
			wu.fftlen = n
			wu.B_done = b1

			if args.check and f.read():
				return None
	except EOFError:
		return None
	except OSError:
		logging.exception("Failed to read the %r file.", filename)
		return None

	return wu


def parse_work_unit_gpuowl(filename):
	"""Parse a GpuOwl checkpoint into a work-unit status record."""
	wu = work_unit()

	try:
		with open(filename, "rb") as f:
			header = f.readline().rstrip(b"\n")

			if not header.startswith(b"OWL "):
				return None

			crc = None

			if header.startswith(b"OWL LL "):
				ll_v1 = LL_v1_RE.match(header)
				ll_v1a = LL_v1a_RE.match(header)

				wu.work_type = WORK_TEST
				ahash = None

				if ll_v1a:
					version, exponent, iteration, crc = ll_v1a.groups()
				elif ll_v1:
					version, exponent, iteration, ahash = ll_v1.groups()
				else:
					logging.error("LL savefile with unknown version: %s", header)
					return None

				wu.n = int(exponent)
				wu.counter = int(iteration)
				wu.shift_count = 0

				if args.check or args.jacobi:
					nWords = (wu.n - 1) // 32 + 1
					size = nWords * 4
					buffer = f.read(size)
					if len(buffer) != size:
						return None
					residue = int.from_bytes(buffer, "little")
					wu.res64 = "{:016X}".format(residue & 0xFFFFFFFFFFFFFFFF)
					wu.res2048 = "{:0512X}".format(residue & (1 << 2048) - 1)

				wu.stage = "LL"
				wu.pct_complete = wu.counter / (wu.n - 2)

				# Python 3.5+
				if args.check and hasattr(hashlib, "blake2b") and ahash is not None:
					ahash = int(ahash, 16)
					h = hashlib.blake2b(digest_size=8)
					h.update(struct.pack("=II", wu.n, wu.counter))
					h.update(buffer)
					aahash = int.from_bytes(h.digest(), "little")
					if ahash != aahash:
						logging.error("Hash error. Expected %X, actual %X.", ahash, aahash)
				if args.jacobi:
					futures.append(executor.submit(jacobi_test_ll, wu, wu.n, residue, filename))
			elif header.startswith(b"OWL PRP "):
				prp_v9 = PRP_v9_RE.match(header)
				prp_v10 = PRP_v10_RE.match(header)
				prp_v11 = PRP_v11_RE.match(header)
				prp_v12 = PRP_v12_RE.match(header)

				wu.work_type = WORK_PRP
				nErrors = None

				if prp_v12:
					version, exponent, iteration, block_size, res64, nErrors, crc = prp_v12.groups()
				elif prp_v11:
					version, exponent, iteration, block_size, res64, nErrors, _B1, _nBits, _start, _nextK, crc = prp_v11.groups()
				elif prp_v10:
					version, exponent, iteration, block_size, res64, nErrors = prp_v10.groups()
				elif prp_v9:
					version, exponent, iteration, block_size, res64 = prp_v9.groups()
				else:
					logging.error("PRP savefile with unknown version: %s", header)
					return None

				wu.n = int(exponent)
				wu.counter = int(iteration)
				wu.shift_count = 0
				wu.L = int(block_size)
				wu.res64 = res64.decode("ascii").upper()
				if nErrors is not None:
					wu.nerr_gcheck = int(nErrors)

				if args.check:
					nWords = (wu.n - 1) // 32 + 1
					size = nWords * 4
					buffer = f.read(size)
					if len(buffer) != size:
						return None
					residue = int.from_bytes(buffer, "little")
					# Getting the original residue from the GEC residue is currently too computationally expensive in Python
					# res64 = int(res64, 16)
					# ares64 = residue & 0xFFFFFFFFFFFFFFFF
					# if res64 != ares64:
					# logging.error("Res64 error. Expected %X, actual %X.", res64, ares64)
					wu.res2048 = "{:0512X}".format(residue & (1 << 2048) - 1)

				wu.stage = "PRP"
				wu.pct_complete = wu.counter / wu.n
			elif header.startswith((b"OWL PM1 ", b"OWL P1 ", b"OWL P1F ")):
				p1_v1 = P1_v1_RE.match(header)
				p1_v2 = P1_v2_RE.match(header)
				p1_v3 = P1_v3_RE.match(header)
				p1final_v1 = P1Final_v1_RE.match(header)

				wu.work_type = WORK_PMINUS1
				wu.pct_complete = None  # ?

				if p1_v3:
					version, exponent, B1, iteration, block = p1_v3.groups()
					wu.counter = int(iteration)
					wu.pct_complete = wu.counter / pm1_stage1_bits_estimate(
						int(exponent), int(B1), 256, int(block) if block else 200
					)

					(crc,) = unpack("=I", f)
				elif p1_v2:
					version, exponent, B1, iteration, _nextK, crc = p1_v2.groups()
					wu.counter = int(iteration)
					wu.pct_complete = wu.counter / pm1_stage1_bits_estimate(int(exponent), int(B1), 256)
				elif p1_v1:
					version, exponent, B1, iteration, nBits = p1_v1.groups()
					wu.counter = int(iteration)
					wu.pct_complete = wu.counter / int(nBits)
				elif p1final_v1:
					version, exponent, B1, crc = p1final_v1.groups()
					wu.pct_complete = 1.0
				else:
					logging.error("P-1 stage 1 savefile with unknown version: %s", header)
					return None

				wu.state = PM1_STATE_STAGE1
				wu.n = int(exponent)
				wu.B_done = int(B1)

				if args.check or args.jacobi:
					nWords = (wu.n - 1) // 32 + 1
					size = nWords * 4
					buffer = f.read(size)
					if len(buffer) != size:
						return None
					residue = int.from_bytes(buffer, "little")

				if args.jacobi:
					if p1_v3:
						expected = pm1_prefix_jacobi(wu.n, wu.B_done, 256, wu.counter, block=int(block) if block else 200)
					elif p1_v1:
						expected = pm1_prefix_jacobi(wu.n, wu.B_done, 256, wu.counter)
					elif p1_v2 or p1final_v1:
						expected = 1
					if expected is not None:
						futures.append(executor.submit(jacobi_test_residue, wu, (1 << wu.n) - 1, residue, expected, filename))

				wu.stage = "S1"
			elif header.startswith(b"OWL P2 "):
				p2_v1 = P2_v1_RE.match(header)
				p2_v2 = P2_v2_RE.match(header)
				p2_v3 = P2_v3_RE.match(header)

				wu.work_type = WORK_PMINUS1
				wu.pct_complete = None  # ?
				nWords = None

				if p2_v3:
					version, exponent, B1, B2, D, _nBuf, nextBlock = p2_v3.groups()
					wu.D = int(D)
					if int(nextBlock) == 0xFFFFFFFF:  # (1 << 32) - 1
						wu.pct_complete = 1.0
				elif p2_v2:
					version, exponent, B1, B2, crc = p2_v2.groups()
					wu.pct_complete = 1.0
				elif p2_v1:
					version, exponent, B1, B2, nWords, kDone = p2_v1.groups()
					nWords = int(nWords)
					wu.pct_complete = int(kDone) / 2880
				else:
					logging.error("P-1 stage 2 savefile with unknown version: %s", header)
					return None

				wu.state = PM1_STATE_STAGE2
				wu.n = int(exponent)
				wu.B_done = int(B1)
				wu.C_done = int(B2)

				if args.check and crc is not None:
					if nWords is None:
						nWords = (wu.n - 1) // 32 + 1
					size = nWords * 4
					buffer = f.read(size)
					if len(buffer) != size:
						return None

				wu.stage = "S2"
			elif header.startswith(b"OWL TF "):
				tf_v2 = TF_v2_RE.match(header)

				wu.work_type = WORK_FACTOR

				if tf_v2:
					version, exponent, bitLo, bitHi, classDone, classTotal = tf_v2.groups()
				else:
					logging.error("TF savefile with unknown version: %s", header)
					return None

				wu.n = int(exponent)
				wu.bits = int(bitLo)
				wu.test_bits = int(bitHi)

				wu.stage = "TF{}-{}".format(wu.bits, wu.test_bits)
				wu.pct_complete = int(classDone) / int(classTotal)
			else:
				logging.error("Unknown save/checkpoint file header: %s", header)
				return None

			# if args.check and f.read():
			# 	return None
	except EOFError:
		return None
	except OSError:
		logging.exception("Failed to read the %r file.", filename)
		return None

	if args.check and crc is not None:
		crc = int(crc)
		acrc = binascii.crc32(buffer) & 0xFFFFFFFF
		if crc != acrc:
			logging.error("CRC error. Expected %X, actual %X.", crc, acrc)

	wu.version = int(version)
	return wu


def parse_work_unit_prpll(filename):
	"""Parse a PRPLL checkpoint into a work-unit status record."""
	wu = work_unit()

	try:
		with open(filename, "rb") as f:
			header = f.readline().rstrip(b"\n")

			if not header.startswith(b"OWL "):
				return None

			elapsed = None

			if header.startswith((b"OWL LL ", b"OWL LLV ")):
				ll_v13 = LL_v13_RE.match(header)
				llv_v1 = LLV_v1_RE.match(header)

				wu.work_type = WORK_TEST

				if ll_v13:
					version, exponent, iteration, elapsed = ll_v13.groups()
				elif llv_v1:
					version, exponent, iteration, elapsed = llv_v1.groups()
				else:
					logging.error("LL savefile with unknown version: %s", header)
					return None

				(crc,) = unpack("=I", f)

				wu.n = int(exponent)
				wu.counter = int(iteration)
				wu.shift_count = 0

				if args.check or args.jacobi:
					nWords = (wu.n - 1) // 32 + 1
					size = nWords * 4
					buffer = f.read(size)
					if len(buffer) != size:
						return None
					residue = int.from_bytes(buffer, "little")
					wu.res64 = "{:016X}".format(residue & 0xFFFFFFFFFFFFFFFF)
					wu.res2048 = "{:0512X}".format(residue & (1 << 2048) - 1)

				wu.stage = "LL"
				wu.pct_complete = wu.counter / (wu.n - 2)

				if args.jacobi:
					futures.append(executor.submit(jacobi_test_ll, wu, wu.n, residue, filename))
			elif header.startswith(b"OWL PRP "):
				prp_v14 = PRP_v14_RE.match(header)
				prp_v13 = PRP_v13_RE.match(header)

				wu.work_type = WORK_PRP
				shift = None

				if prp_v14:
					version, exponent, iteration, block_size, res64, nErrors, elapsed, shift = prp_v14.groups()
				elif prp_v13:
					version, exponent, iteration, block_size, res64, nErrors, elapsed = prp_v13.groups()
				else:
					logging.error("PRP savefile with unknown version: %s", header)
					return None

				(crc,) = unpack("=I", f)

				wu.n = int(exponent)
				wu.counter = int(iteration)
				wu.shift_count = int(shift) if shift else 0
				wu.L = int(block_size)
				wu.res64 = res64.decode("ascii").upper()
				wu.nerr_gcheck = int(nErrors)

				if args.check:
					nWords = (wu.n - 1) // 32 + 1
					size = nWords * 4
					buffer = f.read(size)
					if len(buffer) != size:
						return None
					residue = int.from_bytes(buffer, "little")
					# Getting the original residue from the GEC residue is currently too computationally expensive in Python
					# res64 = int(res64, 16)
					# ares64 = residue & 0xFFFFFFFFFFFFFFFF
					# if res64 != ares64:
					# logging.error("Res64 error. Expected %X, actual %X.", res64, ares64)
					wu.res2048 = "{:0512X}".format(residue & (1 << 2048) - 1)

				wu.stage = "PRP"
				wu.pct_complete = wu.counter / wu.n
			elif header.startswith(b"OWL CERT "):
				cert_v3 = CERT_v3_RE.match(header)
				cert_v2_shift = CERT_v2_shift_RE.match(header)
				cert_v2 = CERT_v2_RE.match(header)
				cert_v1 = CERT_v1_RE.match(header)

				wu.work_type = WORK_CERT
				shift = nErrors = None

				if cert_v3:
					version, exponent, iteration, squarings, nErrors, elapsed, shift = cert_v3.groups()
				elif cert_v2_shift:
					version, exponent, iteration, squarings, elapsed, shift = cert_v2_shift.groups()
				elif cert_v2:
					version, exponent, iteration, squarings, nErrors, elapsed = cert_v2.groups()
				elif cert_v1:
					version, exponent, iteration, squarings, elapsed = cert_v1.groups()
				else:
					logging.error("CERT savefile with unknown version: %s", header)
					return None

				(crc,) = unpack("=I", f)

				wu.n = int(exponent)
				wu.counter = int(iteration)
				wu.shift_count = int(shift) if shift else 0
				if nErrors:
					wu.nerr_gcheck = int(nErrors)

				if args.check:
					nWords = (wu.n - 1) // 32 + 1
					size = nWords * 4
					buffer = f.read(size)
					if len(buffer) != size:
						return None
					residue = int.from_bytes(buffer, "little")
					wu.res64 = "{:016X}".format(residue & 0xFFFFFFFFFFFFFFFF)
					wu.res2048 = "{:0512X}".format(residue & (1 << 2048) - 1)

				wu.stage = "CERT"
				wu.pct_complete = wu.counter / int(squarings)
			elif header.startswith((b"OWL P1 ", b"OWL P1PRP ")):
				p1_v2 = PRPLL_P1_v2_RE.match(header)
				p1_v1 = PRPLL_P1_v1_RE.match(header)
				p1prp_v1 = P1PRP_v1_RE.match(header)

				wu.work_type = WORK_PMINUS1
				wu.pct_complete = None  # ?
				B2 = stage = elapsed = None

				if p1_v2:
					version, exponent, B1, B2, iteration, nBits, nErrors, elapsed = p1_v2.groups()
					wu.pct_complete = int(iteration) / int(nBits)
				elif p1_v1:
					version, exponent, B1, iteration, nBits, nErrors, elapsed = p1_v1.groups()
					wu.pct_complete = int(iteration) / int(nBits)
				elif p1prp_v1:
					version, exponent, B1, B2, _k, _prp64, iteration, stage, nErrors = p1prp_v1.groups()
					stage = int(stage)
					if stage in {1, 2}:
						wu.pct_complete = 1.0
				else:
					logging.error("P-1 stage 1 savefile with unknown version: %s", header)
					return None

				(crc,) = unpack("=I", f)

				wu.state = PM1_STATE_STAGE1 if not stage else PM1_STATE_MIDSTAGE if stage == 1 else PM1_STATE_DONE
				wu.n = int(exponent)
				wu.counter = int(iteration)
				wu.B_done = int(B1)
				if B2:
					wu.interim_C = int(B2)
				wu.nerr_gcheck = int(nErrors)

				if args.check or args.jacobi:
					nWords = (wu.n - 1) // 32 + 1
					size = nWords * 4
					buffer = f.read(size)
					if len(buffer) != size:
						return None
					residue = int.from_bytes(buffer, "little")

				if args.jacobi:
					expected = None
					if p1_v2 or p1_v1:
						expected = pm1_prefix_jacobi(wu.n, wu.B_done, 2, wu.counter)
					if expected is not None:
						futures.append(executor.submit(jacobi_test_residue, wu, (1 << wu.n) - 1, residue, expected, filename))

				wu.stage = "S1"
			elif header.startswith(b"OWL P2 "):
				p2_v3 = PRPLL_P2_v3_RE.match(header)
				p2_v2 = PRPLL_P2_v2_RE.match(header)
				p2_v1 = PRPLL_P2_v1_RE.match(header)

				wu.work_type = WORK_PMINUS1

				if p2_v3:
					version, exponent, iteration, B1, B2, D, _M, _plan, _x64, _nMul, elapsed, _errors = p2_v3.groups()
				elif p2_v2:
					version, exponent, iteration, B1, B2, D, _M, _plan, _x64, _nMul, elapsed = p2_v2.groups()
				elif p2_v1:
					version, exponent, iteration, B1, B2, D, _x64, _nMul, elapsed = p2_v1.groups()
				else:
					logging.error("P-1 stage 2 savefile with unknown version: %s", header)
					return None

				(crc,) = unpack("=I", f)

				wu.B_done = int(B1)
				wu.C_done = int(B2)
				wu.D = int(D)
				k_begin = (wu.B_done + 1 + wu.D // 2) // wu.D
				k_end = (wu.C_done + wu.D // 2) // wu.D + 1

				wu.state = PM1_STATE_STAGE2
				wu.n = int(exponent)
				wu.counter = int(iteration) - k_begin

				if args.check:
					nWords = (wu.n - 1) // 32 + 1
					size = nWords * 4
					buffer = f.read(size)
					if len(buffer) != size:
						return None

				wu.stage = "S2"
				wu.pct_complete = wu.counter / (k_end - k_begin)
			else:
				logging.error("Unknown save/checkpoint file header: %s", header)
				return None

			if args.check and f.read():
				return None
	except EOFError:
		return None
	except OSError:
		logging.exception("Failed to read the %r file.", filename)
		return None

	if args.check:
		crc = int(crc)
		acrc = binascii.crc32(buffer) & 0xFFFFFFFF
		if crc != acrc:
			logging.error("CRC error. Expected %X, actual %X.", crc, acrc)

	wu.version = int(version)
	if elapsed:
		wu.total_time = int(float(elapsed) * 1000 * 1000)

	return wu


def parse_work_unit_prmers(filename, exponent, curve):
	"""Parse a PrMers checkpoint into a work-unit status record."""
	wu = work_unit()

	try:
		with open(filename, "rb") as f:
			if args.check or args.jacobi:
				f.seek(0, 2)  # os.SEEK_END
				size = f.tell()
				f.seek(0)
				if args.check:
					buffer = f.read(size - 4)
					(crc,) = unpack("=I", f)
					acrc = (~binascii.crc32(buffer) ^ 0xA23777AC) & 0xFFFFFFFF
					if crc != acrc:
						logging.error("CRC error. Expected %X, actual %X.", crc, acrc)
					f.seek(0)

			name = os.path.basename(filename)

			if name.startswith("llsafe_m_"):
				wu.work_type = WORK_TEST

				version, p = unpack("=iI", f)

				if not 1 <= version <= 3:
					logging.error("LL savefile with unknown version = %s", version)
					return None

				if version >= 3:
					(_backend,) = unpack("=I", f)

				i, et = unpack("=Qd", f)

				if version >= 2:
					_itersave, _jsave = unpack("=QQ", f)

				wu.counter = i

				wu.stage = "LL"
				wu.pct_complete = i / (p - 1)
			elif name.startswith("llsafe2_m_"):
				wu.work_type = WORK_TEST

				version, p, _backend, i = unpack("=iIII", f)

				if not 2 <= version <= 3:
					logging.error("LL savefile with unknown version = %s", version)
					return None

				if version >= 3:
					(_itersave,) = unpack("=I", f)

				(et,) = unpack("=d", f)

				wu.counter = i

				wu.stage = "LL"
				wu.pct_complete = i / (p - 2)
			elif name.startswith(("wagstaff_m_", "llunsafe_m_", "m_")):
				wu.work_type = WORK_TEST if name.startswith("llunsafe_m_") else WORK_PRP

				version, p = unpack("=iI", f)

				if version == 1:
					i, et = unpack("=Id", f)
				elif 2 <= version <= 4:
					_mode, _backend, i, et = unpack("=IIId", f)
					if version >= 3:
						(_block,) = unpack("=I", f)
					if version >= 4:
						(_good_iter,) = unpack("=I", f)
				else:
					logging.error("LL/PRP savefile with unknown version = %s", version)
					return None

				wu.counter = i

				if name.startswith("wagstaff_m_"):
					wu.c = 1
					wu.known_factors = (3,)
					wu.stage = "PRP"
					wu.pct_complete = i / (p >> 1)
				elif name.startswith("llunsafe_m_"):
					wu.stage = "LL"
					wu.pct_complete = i / (p - 2)
				else:
					wu.stage = "PRP"
					wu.pct_complete = i / p
			elif name.startswith("pm1_m_"):
				wu.work_type = WORK_PMINUS1

				version, p = unpack("=iI", f)

				if version == 3:
					i, et = unpack("=Id", f)
				elif version == 4:
					i, et = unpack("=Qd", f)
				else:
					logging.error("P-1 stage 1 savefile with unknown version = %s", version)
					return None

				f.seek(-struct.calcsize("=QQBQQI"), 2)  # os.SEEK_END

				_chunk_idx, _start_p, _first, processed_bits, _bits_in_chunk = unpack("=QQBQQ", f)

				wu.state = PM1_STATE_STAGE1
				wu.counter = processed_bits

				wu.stage = "S1"
				wu.pct_complete = processed_bits / (processed_bits + i)
			elif name.startswith("pm1_s2_m_"):
				wu.work_type = WORK_PMINUS1

				version, p, B1u, B2u, _D, cur_p, _cur_idx, et = unpack("=iIQQQQQd", f)

				if version != 10:
					logging.error("P-1 stage 2 savefile with unknown version = %s", version)
					return None

				wu.state = PM1_STATE_STAGE2
				p0 = next_prime(B1u)
				wu.counter = cur_p - p0
				wu.B_done = B1u
				wu.C_done = B2u

				wu.stage = "S2"
				wu.pct_complete = wu.counter / (B2u - p0)
			elif name.startswith("pm1_s2_vtrace_"):
				wu.work_type = WORK_PMINUS1

				version, p, B1u, B2u, D, saved_p, saved_idx, _saved_k, et = unpack("=iIQQQQQQd", f)

				if version != (23 if name.startswith("pm1_s2_vtrace_producttree_m_") else 24):
					logging.error("P-1 stage 2 savefile with unknown version = %s", version)
					return None

				if name.startswith("pm1_s2_vtrace_producttree_m_"):
					k0 = (B1u + D // 2) // D
					k1 = (B2u + D // 2) // D
					wu.counter = saved_idx
					wu.pct_complete = (saved_p - k0) / (k1 - k0)
				else:
					p0 = next_prime(B1u)
					wu.counter = saved_p - p0
					wu.pct_complete = wu.counter / (B2u - p0)

				wu.state = PM1_STATE_STAGE2
				wu.B_done = B1u
				wu.C_done = B2u

				wu.stage = "S2"
			elif name.startswith("pm1_s3_m_"):
				wu.work_type = WORK_PMINUS1

				version, p, B3u, cur_b, et = unpack("=iIQQd", f)

				if version != 2:
					logging.error("P-1 stage 3 savefile with unknown version = %s", version)
					return None

				wu.state = PM1_STATE_DONE
				wu.counter = cur_b

				wu.stage = "S3"
				wu.pct_complete = cur_b / B3u
			elif name.startswith("pm1_s4_m_"):
				wu.work_type = WORK_PMINUS1

				version, p, _digits, _seed, tb, cur_i, et = unpack("=iIIQQQd", f)

				if version != 1:
					logging.error("P-1 stage 4 savefile with unknown version = %s", version)
					return None

				wu.state = PM1_STATE_DONE
				wu.counter = cur_i

				wu.stage = "S4"
				wu.pct_complete = (tb - cur_i) / tb
			elif name.startswith(("ecm_m_", "ecm_te_m_")):
				wu.work_type = WORK_ECM

				version, p, i, nb, B1, et, _curve_seed, _family = unpack("=iIIIQdQB", f)

				if name.startswith("ecm_te_m_"):
					if version not in {1, 2}:
						logging.error("ECM stage 1 savefile with unknown version = %s", version)
						return None

					if version == 2:
						(_sigma_id,) = unpack("=Q", f)
				else:
					if version not in {1, 5, 10}:
						logging.error("ECM stage 1 savefile with unknown version = %s", version)
						return None

					if version == 5:
						(_te_stage1_flag,) = unpack("=B", f)
					elif version == 10:
						_construction_tag, _torsion_curve_k = unpack("=BQ", f)

				wu.state = ECM_STATE_STAGE1
				wu.curve = curve + 1
				wu.counter = i
				wu.B = B1

				wu.stage = "C{}S1".format(curve + 1)
				wu.pct_complete = i / nb
			elif name.startswith(("ecm2_m_", "ecm2_te_m_")):
				wu.work_type = WORK_ECM

				version, p, idx, cnt, B1, B2 = unpack("=iIIIQQ", f)

				in_chunk = chunk_bits = 0

				if name.startswith("ecm2_te_m_"):
					if version == 2:
						(et,) = unpack("=d", f)
					elif version == 3:
						et, _seed, _family = unpack("=dQB", f)
					elif version == 4:
						_seed, _family, et = unpack("=QBd", f)
					elif version in {5, 6}:
						_seed, _family, et, in_chunk, chunk_start, chunk_end, chunk_bits, chunk_steps = unpack("=QBdBIIII", f)
					elif version == 7:
						_seed, _family, _sigma_id, et, in_chunk, chunk_start, chunk_end, chunk_bits, chunk_steps = unpack(
							"=QBQdBIIII", f
						)
					else:
						logging.error("ECM stage 2 savefile with unknown version = %s", version)
						return None
				else:
					if version == 2:
						(et,) = unpack("=d", f)
					elif version == 3:
						et, _seed, _family = unpack("=dQB", f)
					elif version == 4:
						_seed, _family, et = unpack("=QBd", f)
					elif version in {6, 7, 8, 9, 11}:
						_seed, _family, et, in_chunk, chunk_start, chunk_end, chunk_bits, chunk_steps = unpack("=QBdBIIII", f)
					else:
						logging.error("ECM stage 2 savefile with unknown version = %s", version)
						return None

				if in_chunk and chunk_bits:
					idx = chunk_start + ((chunk_end - chunk_start) * min(chunk_steps, chunk_bits) // chunk_bits)

				wu.state = ECM_STATE_STAGE2
				wu.curve = curve + 1
				wu.counter = idx
				wu.B = B1
				wu.C = B2

				wu.stage = "C{}S2".format(curve + 1)
				wu.pct_complete = idx / cnt
			else:
				logging.error("Unknown save/checkpoint file: %r", filename)
				return None
	except EOFError:
		return None
	except OSError:
		logging.exception("Failed to read the %r file.", filename)
		return None

	if exponent != p:
		logging.error("Expecting the exponent %s, but found %s", exponent, p)
		return None

	wu.n = p
	wu.total_time = int(et * 1000 * 1000)

	wu.version = version
	return wu


def mfaktx_calculate_k(exp, bits):
	"""Return the largest starting k used by mfaktc/mfakto for the specified bit level."""

	tmp_low = 1 << (bits - 1)
	tmp_low -= 1
	k = tmp_low // exp

	if k == 0:
		k = 1
	return k


def mfaktx_class_needed(exp, k_min, c, more_classes, wagstaff):
	"""Return whether an mfaktc/mfakto residue class contains factor candidates worth testing."""

	if (
		(2 * (exp % 8) * ((k_min + c) % 8)) % 8 != (6 if wagstaff else 2)
		and ((2 * (exp % 8) * ((k_min + c) % 8)) % 8 != 4)
		and ((2 * (exp % 3) * ((k_min + c) % 3)) % 3 != 2)
		and ((2 * (exp % 5) * ((k_min + c) % 5)) % 5 != 4)
		and ((2 * (exp % 7) * ((k_min + c) % 7)) % 7 != 6)
	) and (not more_classes or (2 * (exp % 11) * ((k_min + c) % 11)) % 11 != 10):
		return True

	return False


def mfaktx_pct_complete(exp, bits, num_classes, cur_class, wagstaff=False):
	"""Return mfaktc/mfakto trial-factoring completion as a fraction of required classes."""
	# Lines of code with comments below are taken from mfaktc.c

	cur_class += 1  # the checkpoint contains the last complete processed class!

	if num_classes in {4620, 420}:
		if num_classes == 4620:
			more_classes = True
			max_class_number = 960
		elif num_classes == 420:
			more_classes = False
			max_class_number = 96

		k_min = mfaktx_calculate_k(exp, bits)
		k_min -= k_min % num_classes  # k_min is now 0 mod num_classes

		class_counter = sum(1 for i in range(cur_class) if mfaktx_class_needed(exp, k_min, i, more_classes, wagstaff))

		return class_counter / max_class_number

	# This should never happen
	return cur_class / num_classes


def parse_work_unit_mfaktc(filename):
	"""Parse an mfaktc checkpoint into a work-unit status record."""
	wu = work_unit(WORK_FACTOR)

	try:
		with open(filename, "rb") as f:
			header = f.readline().rstrip(b"\r\n")

			if args.check and f.read():
				return None
	except OSError:
		logging.exception("Failed to read the %r file.", filename)
		return None

	mfaktc_tf = MFAKTC_TF_RE.match(header)

	if mfaktc_tf:
		name_numbers, exp, bit_min, bit_max, num_classes, version, cur_class, num_factors, factors_string, bit_level_time, i = (
			mfaktc_tf.groups()
		)
	else:
		logging.error("Failed to parse checkpoint file header: %s", header)
		return None

	if args.check:
		chksum = binascii.crc32(header.rsplit(None, 1)[0]) & 0xFFFFFFFF
		i = int(i, 16)
		if chksum != i:
			logging.error("Checksum error. Got %X, expected %X.", chksum, i)

	wagstaff = name_numbers == b"W"  # Wagstaff
	if wagstaff:
		wu.c = 1
		wu.known_factors = (3,)

	wu.n = int(exp)
	wu.bits = int(bit_min)
	wu.test_bits = int(bit_max)
	wu.num_factors = int(num_factors)

	if args.check and factors_string and factors_string != b"0":
		factors = [int(factor.strip(b'"')) for factor in factors_string.split(b",")]
		for factor in factors:
			modulus = 3 * factor if wagstaff else factor
			if pow(2, wu.n, modulus) != (modulus - 1 if wagstaff else 1):
				logging.error("%r file contained bad factor: %s.", filename, factor)

	if bit_level_time:
		wu.total_time = int(bit_level_time) * 1000

	wu.stage = "TF{}-{}".format(wu.bits, wu.test_bits)
	wu.pct_complete = mfaktx_pct_complete(wu.n, wu.bits, int(num_classes), int(cur_class), wagstaff)

	wu.version = version.decode()
	return wu


def parse_work_unit_mfakto(filename):
	"""Parse an mfakto checkpoint into a work-unit status record."""
	wu = work_unit(WORK_FACTOR)

	try:
		with open(filename, "rb") as f:
			header = f.readline().rstrip(b"\r\n")

			if args.check and f.read():
				return None
	except OSError:
		logging.exception("Failed to read the %r file.", filename)
		return None

	mfakto_tf = MFAKTO_TF_RE.match(header)

	if mfakto_tf:
		exp, bit_min, bit_max, num_classes, version, cur_class, num_factors, factors_string, bit_level_time, i = mfakto_tf.groups()
	else:
		logging.error("Failed to parse checkpoint file header: %s", header)
		return None

	if args.check:
		chksum = binascii.crc32(header.rsplit(None, 1)[0]) & 0xFFFFFFFF
		i = int(i, 16)
		if chksum != i:
			logging.error("Checksum error. Got %X, expected %X.", chksum, i)

	wu.n = int(exp)
	wu.bits = int(bit_min)
	wu.test_bits = int(bit_max)
	wu.num_factors = int(num_factors)

	if args.check and factors_string and factors_string != b"0":
		factors = [int(factor.strip(b'"')) for factor in factors_string.split(b",")]
		for factor in factors:
			if pow(2, wu.n, factor) != 1:
				logging.error("%r file contained bad factor: %s.", filename, factor)

	if bit_level_time:
		wu.total_time = int(bit_level_time) * 1000

	wu.stage = "TF{}-{}".format(wu.bits, wu.test_bits)
	wu.pct_complete = mfaktx_pct_complete(wu.n, wu.bits, int(num_classes), int(cur_class))

	wu.version = version.decode()
	return wu


def parse_work_unit_primepath(filename):
	"""Parse a PrimePath checkpoint into a work-unit status record."""
	wu = work_unit(WORK_FACTOR)

	try:
		with open(filename, "rb") as f:
			header = f.read()
	except OSError:
		logging.exception("Failed to read the %r file.", filename)
		return None

	primepath_tf = PRIMEPATH_TF_RE.match(header)

	if primepath_tf:
		exponent, bit_lo, bit_hi, current_k, _tested, elapsed_sec, _assignment_key, _timestamp = primepath_tf.groups()
	else:
		logging.error("Failed to parse checkpoint file header: %s", header)
		return None

	wu.n = int(exponent)
	wu.bits = int(bit_lo)
	wu.test_bits = int(bit_hi)
	wu.total_time = int(float(elapsed_sec) * 1000 * 1000)

	wu.stage = "TF{}-{}".format(wu.bits, wu.test_bits)
	k_start = (1 << wu.bits) // (wu.n << 1)
	k_end = (1 << wu.test_bits) // (wu.n << 1)
	wu.pct_complete = (int(current_k) - k_start) / (k_end - k_start)

	return wu


def parse_proof(filename):
	"""Parse a PRP proof file into a work-unit status record."""
	wu = work_unit(WORK_PRP)

	try:
		with open(filename, "rb") as f:
			header = f.readline().rstrip(b"\n")
			if header != b"PRP PROOF":
				return None

			try:
				header, _, version = f.readline().rstrip(b"\n").partition(b"=")
				if header != b"VERSION":
					logging.error("Failed to get the version number from proof header")
					return None
				wu.version = int(version)
				if wu.version not in {1, 2}:
					logging.error("PRP proof file with unknown version = %s", version)
					return None

				header, _, _hashlen = f.readline().rstrip(b"\n").partition(b"=")
				if header != b"HASHSIZE":
					logging.error("Failed to get the hash size from proof header")
					return None

				header, _, power = f.readline().rstrip(b"\n").partition(b"=")
				power, _, power_mult = power.partition(b"x")
				if header != b"POWER":
					logging.error("Failed to get the power from proof header")
					return None
				wu.proof_power = int(power)
				wu.proof_power_mult = int(power_mult) if power_mult else 1

				header = f.readline().rstrip(b"\n")
				if header.startswith(b"BASE="):
					_header, _, base = header.partition(b"=")
					wu.prp_base = int(base)
					header = f.readline().rstrip(b"\n")
				else:
					wu.prp_base = 3

				header, _, number = header.partition(b"=")
				if header != b"NUMBER":
					logging.error("Failed to get the number from proof header")
					return None
				proof_number = PROOF_NUMBER_RE.match(number)
				if not proof_number:
					logging.error("Failed to parse the number from proof header: %r", number)
					return None
				_, number, exponent, k, b, n, c, factors = proof_number.groups()
				if exponent:
					if number.startswith(b"M"):
						wu.n = int(exponent)
					elif number.startswith(b"F"):
						wu.n = 1 << int(exponent)
						wu.c = 1
					else:
						wu.c = int(exponent) - 1
				else:
					if k:
						wu.k = int(k)
					wu.b = int(b)
					wu.n = int(n)
					wu.c = int(c)
				if factors:
					wu.known_factors = tuple(map(int, factors.split(b"/")))
			except ValueError as e:
				logging.exception("Unable to parse proof header: %s: %s", type(e).__name__, e)
				return False

			proof_header_size = f.tell()
			f.seek(0, 2)  # os.SEEK_END
			proof_file_size = f.tell()
			residue_size = -(math.ceil(math.log2(wu.k) + wu.n * math.log2(wu.b)) // -8)
			proofs_written = (proof_file_size - proof_header_size) // ((wu.proof_power + 1) * residue_size)

			if args.check and wu.version == 2 and proofs_written == wu.proof_power_mult:
				f.seek(proof_header_size)
				for _ in range(1, wu.proof_power_mult):
					f.seek((wu.proof_power + 1) * residue_size, 1)  # os.SEEK_CUR
				buffer = f.read(residue_size)
				if len(buffer) != residue_size:
					return None
				residue = int.from_bytes(buffer, "little")
				if wu.c != 1:
					modulus = wu.k * (1 << wu.n) + wu.c
					# Python 3.8+
					# pow(pow(wu.prp_base, 1 - wu.c, modulus), -1, modulus)
					inverse = (
						invmod(pow(wu.prp_base, 1 - wu.c, modulus), modulus) if wu.c < 1 else pow(wu.prp_base, -(1 - wu.c), modulus)
					)
					residue = (residue * inverse) % modulus
				wu.res64 = "{:016X}".format(residue & 0xFFFFFFFFFFFFFFFF)
				wu.res2048 = "{:0512X}".format(residue & (1 << 2048) - 1)
	except OSError:
		logging.exception("Failed to read the %r file.", filename)
		return None

	wu.stage = "Proof"
	wu.pct_complete = proofs_written / wu.proof_power_mult
	return wu


def one_line_status(file, num, index, wu):
	"""Return a one-line human-readable status summary for a work unit."""
	stage = None
	if wu.work_type == WORK_CERT:
		work_type_str = "Certify"
		temp = ["Iter: {:n}".format(wu.counter)]
		if wu.shift_count is not None:
			temp.append("Shift: {:n}".format(wu.shift_count))
	elif wu.work_type == WORK_FACTOR:
		work_type_str = "Factor"
		temp = ["Bits: {}{}".format(wu.bits, " to {}".format(wu.test_bits) if wu.test_bits else "")]
		if wu.factor_found:
			temp.append("Factor found!")
		if wu.num_factors:
			temp.append("{:n} factor{} found!".format(wu.num_factors, "s" if wu.num_factors > 1 else ""))
	elif wu.work_type == WORK_TEST:
		# work_type_str = "Lucas-Lehmer"
		work_type_str = "LL"
		# temp = ["Iter: {:n} / {:n}".format(wu.counter, wu.n - 2)]
		temp = ["Iter: {:n}".format(wu.counter), "", ""]
		if wu.shift_count is not None:
			temp.append("Shift: {:n}".format(wu.shift_count))
		if wu.fftlen:
			temp.append("FFT: {}".format(output_unit(wu.fftlen, SCALE.IEC)))
	elif wu.work_type == WORK_PRP:
		work_type_str = "PRP"
		# temp = ["Iter: {:n} / {:n}".format(wu.counter, wu.n)]
		temp = ["Iter: {:n}".format(wu.counter) if wu.counter is not None else "", "", ""]
		if wu.shift_count is not None:
			temp.append("Shift: {:n}".format(wu.shift_count))
		if wu.fftlen:
			temp.append("FFT: {}".format(output_unit(wu.fftlen, SCALE.IEC)))
		if wu.L:
			temp.append("Block Size: {:n}".format(wu.L))
		if wu.prp_base and wu.prp_base != 3:
			temp.append("Base: {}".format(wu.prp_base))
		if wu.residue_type and wu.residue_type != 1:
			temp.append("Residue Type: {}".format(wu.residue_type))
		if wu.proof_power:
			temp.append(
				"Proof Power: {}{}".format(wu.proof_power, "x{}".format(wu.proof_power_mult) if wu.proof_power_mult > 1 else "")
			)
	elif wu.work_type == WORK_ECM:
		work_type_str = "ECM"
		stage = ECM_STATES[wu.state]
		temp = [
			"{} Curve #{:n}, s={:.0f}".format(ECM_SIGMA_TYPES[wu.sigma_type], wu.curve, wu.sigma)
			if wu.sigma
			else "Curve #{:n}".format(wu.curve),
			"B1={}".format(wu.B),
			"B2={}".format(wu.C) if wu.C else "",
		]
		if wu.B2_start:
			temp.append("B2_start={}".format(wu.B2_start))
		if wu.fftlen:
			temp.append("FFT: {}".format(output_unit(wu.fftlen, SCALE.IEC)))
	elif wu.work_type == WORK_PMINUS1:
		work_type_str = "P-1"
		stage = PM1_STATES[wu.state]
		B1 = wu.interim_B or wu.B_done or wu.stage0_bitnum
		B2 = wu.interim_C or wu.C_done
		# if B2 and B2 > B1:
		temp = [
			"E={}{}".format(wu.E, ", Iter: {:n}".format(wu.counter) if wu.counter is not None else "")
			if wu.E is not None and wu.E >= 2
			else "Iter: {:n}".format(wu.counter)
			if wu.counter is not None
			else "",
			"B1={}".format(B1) if B1 else "",
			"B2={}".format(B2) if B2 else "",
		]
		if wu.B2_start:
			temp.append("B2_start={}".format(wu.B2_start))
		if wu.shift_count is not None:
			temp.append("Shift: {:n}".format(wu.shift_count))
		if wu.fftlen:
			temp.append("FFT: {}".format(output_unit(wu.fftlen, SCALE.IEC)))
	elif wu.work_type == WORK_PPLUS1:
		work_type_str = "P+1"
		stage = PP1_STATES[wu.state]
		B1 = wu.interim_B or wu.B_done
		temp = ["Start={}/{}".format(wu.numerator, wu.denominator), "B1={}".format(B1)]
		B2 = wu.interim_C or wu.C_done
		# if B2 and B2 > B1:
		if B2:
			temp.append("B2={}".format(B2))
		if wu.B2_start:
			temp.append("B2_start={}".format(wu.B2_start))

	if wu.res64:
		if args.long and (wu.res35m1 is not None or wu.res36m1 is not None):
			temp.extend((
				"Res64: {}".format(wu.res64),
				"Res35m1: {}".format(wu.res35m1) if wu.res35m1 is not None else "",
				"Res36m1: {}".format(wu.res36m1) if wu.res36m1 is not None else "",
			))
		else:
			temp.append("Residue: {}".format(wu.res64))
	if wu.jacobi is not None:
		temp.append("Jacobi: {:n} ({})".format(wu.jacobi, "Passed" if wu.jacobi == wu.jacobi_expected else "Failed"))
	if wu.total_time:
		temp.append(
			"Time: {}{}".format(
				timedelta(microseconds=wu.total_time),
				", {:n} ms/iter".format((wu.total_time / wu.counter) / 1000) if wu.counter else "",
			)
		)
	if wu.error_count:
		error_count = wu.error_count
		temp.append(
			"Errors: {:08X}{}{}{}".format(
				error_count,
				", Roundoff: {:n}".format((error_count >> 8) & 0x3F) if error_count & 0x3F00 else "",
				", Jacobi: {:n}".format((error_count >> 4) & 0xF) if error_count & 0xF0 else "",
				", Gerbicz: {:n}".format((error_count >> 20) & 0xF) if error_count & 0xF00000 else "",
			)
		)
	if wu.nerr_roe:
		temp.append("Roundoff errors: {:n}".format(wu.nerr_roe))
	if wu.nerr_gcheck:
		temp.append("Gerbicz errors: {:n}".format(wu.nerr_gcheck))

	result = [
		assignment_to_str(wu) if not index else "",
		"{:n}. {}".format(num + 1, os.path.basename(file)) if num >= 0 else os.path.basename(file),
	]
	if args.long:
		date = datetime.fromtimestamp(os.path.getmtime(file))
		size = os.path.getsize(file)
		result.extend(("{}B".format(output_unit(size)), "{:%Y-%m-%d %H:%M:%S}".format(date)))  # "%F %T"
	result.extend((
		work_type_str,
		"{}, {}".format(stage, wu.stage) if stage else "Stage: {}".format(wu.stage),
		"?%" if wu.pct_complete is None else "{:.4%}".format(wu.pct_complete),
	))
	result.extend(temp)

	return result


def json_status(file, wu, program):
	"""Return a JSON-compatible status mapping for a work unit and source program."""
	result = OrderedDict((
		("program", program),
		("k", wu.k),
		("b", wu.b),
		("n", wu.n),
		("c", wu.c),
		("exponent", assignment_to_str(wu)),
		("work_type", wu.work_type),
		("stage", wu.stage),
		("pct_complete", wu.pct_complete),
		("version", wu.version),
	))
	if wu.known_factors is not None:
		result["known_factors"] = tuple(map(str, wu.known_factors))
	if args.long:
		result["date"] = os.path.getmtime(file)
		result["size"] = os.path.getsize(file)

	if wu.work_type == WORK_CERT:
		result["counter"] = wu.counter
		if wu.shift_count is not None:
			result["shift_count"] = wu.shift_count
	elif wu.work_type == WORK_FACTOR:
		result["bits"] = wu.bits
		if wu.test_bits:
			result["test_bits"] = wu.test_bits
		if wu.factor_found is not None:
			result["factor_found"] = wu.factor_found
		if wu.num_factors is not None:
			result["num_factors"] = wu.num_factors
	elif wu.work_type == WORK_TEST:
		result["counter"] = wu.counter
		if wu.shift_count is not None:
			result["shift_count"] = wu.shift_count
		if wu.fftlen:
			result["fftlen"] = wu.fftlen
	elif wu.work_type == WORK_PRP:
		if wu.counter is not None:
			result["counter"] = wu.counter
		if wu.shift_count is not None:
			result["shift_count"] = wu.shift_count
		if wu.fftlen:
			result["fftlen"] = wu.fftlen
		if wu.L:
			result["L"] = wu.L
		if wu.prp_base:
			result["prp_base"] = wu.prp_base
		if wu.residue_type:
			result["residue_type"] = wu.residue_type
		if wu.proof_power:
			result["proof_power"] = wu.proof_power
			result["proof_power_mult"] = wu.proof_power_mult
		if wu.isProbablePrime is not None:
			result["isProbablePrime"] = wu.isProbablePrime
	elif wu.work_type == WORK_ECM:
		result["state"] = wu.state
		result["curve"] = wu.curve
		if wu.sigma:
			result["sigma"] = wu.sigma
			result["sigma_type"] = wu.sigma_type
		result["B"] = wu.B
		if wu.C is not None:
			result["C"] = wu.C
		if wu.D is not None:
			result["D"] = wu.D
		if wu.B2_start is not None:
			result["B2_start"] = wu.B2_start
		if wu.fftlen:
			result["fftlen"] = wu.fftlen
	elif wu.work_type == WORK_PMINUS1:
		result["state"] = wu.state
		if wu.E is not None:
			result["E"] = wu.E
		if wu.counter is not None:
			result["counter"] = wu.counter
		if wu.interim_B is not None:
			result["interim_B"] = wu.interim_B
		if wu.B_done is not None:
			result["B_done"] = wu.B_done
		if wu.stage0_bitnum is not None:
			result["stage0_bitnum"] = wu.stage0_bitnum
		if wu.interim_C is not None:
			result["interim_C"] = wu.interim_C
		if wu.C_done is not None:
			result["C_done"] = wu.C_done
		if wu.D is not None:
			result["D"] = wu.D
		if wu.B2_start is not None:
			result["B2_start"] = wu.B2_start
		if wu.shift_count is not None:
			result["shift_count"] = wu.shift_count
		if wu.fftlen:
			result["fftlen"] = wu.fftlen
	elif wu.work_type == WORK_PPLUS1:
		result["state"] = wu.state
		result["numerator"] = wu.numerator
		result["denominator"] = wu.denominator
		if wu.interim_B is not None:
			result["interim_B"] = wu.interim_B
		if wu.B_done is not None:
			result["B_done"] = wu.B_done
		if wu.interim_C is not None:
			result["interim_C"] = wu.interim_C
		if wu.C_done is not None:
			result["C_done"] = wu.C_done
		if wu.B2_start is not None:
			result["B2_start"] = wu.B2_start

	if wu.res64:
		result["res64"] = wu.res64
	if wu.res35m1 is not None:
		result["res35m1"] = wu.res35m1
	if wu.res36m1 is not None:
		result["res36m1"] = wu.res36m1
	if wu.res2048:
		result["res2048"] = wu.res2048
	if wu.jacobi is not None:
		result["jacobi"] = wu.jacobi
		result["jacobi_expected"] = wu.jacobi_expected
	if wu.total_time:
		result["total_time"] = wu.total_time
	if wu.error_count is not None:
		result["error_count"] = wu.error_count
	if wu.nerr_roe is not None:
		result["nerr_roe"] = wu.nerr_roe
	if wu.nerr_gcheck is not None:
		result["nerr_gcheck"] = wu.nerr_gcheck

	return result


def main(dirs):
	"""Parse command-line options, scan requested paths, and print work-unit status output."""
	results = OrderedDict()

	for adir in dirs:
		aresults = results[adir] = OrderedDict()
		if args.prime95:
			aaresults = aresults["Prime95/MPrime"] = []
			entries = OrderedDict()
			for entry in glob.iglob(os.path.join(adir, "[pfemnc][A-Y0-9]*")):
				filename = os.path.basename(entry)
				match = PRIME95_RE.match(filename)
				if match:
					root, _ = os.path.splitext(filename)
					entries.setdefault(root, []).append((
						int(match.group(2)) if match.group(2) else 1 if match.group(1) else 0,
						entry,
					))
			for entry in entries.values():
				for j, (num, file) in enumerate(sorted(entry)):
					result = parse_work_unit_prime95(file)
					if result is not None:
						aaresults.append((j, num, file, result))
					else:
						logging.error("Unable to parse the %r save/checkpoint file", file)

		if args.mlucas:
			aaresults = aresults["Mlucas"] = []
			entries = OrderedDict()
			for entry in glob.iglob(os.path.join(adir, "[pfq][0-9]*")):
				match = MLUCAS_RE.match(os.path.basename(entry))
				if match:
					exponent = int(match.group(2))
					stage = match.group(3) and int(match.group(3))
					entries.setdefault(exponent, []).append((
						1 if stage is None else stage,
						-1 if match.group(4) else 0 if stage or match.group(1) in {"p", "f"} else 1,
						entry,
					))
			for exponent, entry in entries.items():
				for j, (stage, num, file) in enumerate(sorted(entry)):
					if file.endswith("_prod"):
						result = parse_work_unit_mlucas_s1_prod(file, exponent)
						if result is not None:
							result, _, _ = result
					else:
						result = parse_work_unit_mlucas(file, exponent, stage)
					if result is not None:
						aaresults.append((j, num, file, result))
					else:
						logging.error("Unable to parse the %r save/checkpoint file", file)

		if args.cudalucas:
			aaresults = aresults["CUDALucas"] = []
			entries = OrderedDict()
			for entry in glob.iglob(os.path.join(adir, "[ct][0-9]*")):
				match = CUDALUCAS_RE.match(os.path.basename(entry))
				if match:
					exponent = int(match.group(2))
					entries.setdefault(exponent, []).append((0 if match.group(1) == "c" else 1, entry))
			for exponent, entry in entries.items():
				for j, (num, file) in enumerate(sorted(entry)):
					result = parse_work_unit_cudalucas(file, exponent)
					if result is not None:
						aaresults.append((j, num, file, result))
					else:
						logging.error("Unable to parse the %r save/checkpoint file", file)

		if args.cudapm1:
			aaresults = aresults["CUDAPm1"] = []
			entries = OrderedDict()
			for entry in glob.iglob(os.path.join(adir, "[ct][0-9]*s[12]")):
				match = CUDAPM1_RE.match(os.path.basename(entry))
				if match:
					exponent = int(match.group(2))
					entries.setdefault(exponent, []).append((int(match.group(3)), 0 if match.group(1) == "c" else 1, entry))
			for exponent, entry in entries.items():
				for j, (_stage, num, file) in enumerate(sorted(entry)):
					result = parse_work_unit_cudapm1(file, exponent)
					if result is not None:
						aaresults.append((j, num, file, result))
					else:
						logging.error("Unable to parse the %r save/checkpoint file", file)

		if args.gpuowl:
			aaresults = aresults["GpuOwl"] = []
			entries = OrderedDict()
			for entry in chain.from_iterable(
				map(
					glob.iglob,
					(
						os.path.join(adir, "ll-[0-9]*", "[0-9]*.*"),
						os.path.join(adir, "[0-9]*", "[0-9]*.*"),
						os.path.join(adir, "[0-9]*", "unverified.*"),
						os.path.join(adir, "[0-9]*.owl"),
					),
				)
			):
				match = GPUOWL_RE.search(entry)
				if match:
					exponent = int(match.group(1))
					entries.setdefault(exponent, []).append((
						-1 if match.group(3) or match.group(4) else 1 if match.group(5) or match.group(6) or match.group(7) else 0,
						entry,
					))
			for entry in entries.values():
				for j, (num, file) in enumerate(sorted(entry)):
					result = parse_work_unit_gpuowl(file)
					if result is not None:
						aaresults.append((j, num, file, result))
					else:
						logging.error("Unable to parse the %r save/checkpoint file", file)

		if args.prpll:
			aaresults = aresults["PRPLL"] = []
			entries = OrderedDict()
			for entry in chain.from_iterable(
				map(
					glob.iglob,
					(
						os.path.join(adir, "*-[0-9]*", "[0-9]*-[0-9]*.*"),
						os.path.join(adir, "[0-9]*", "[0-9]*-[0-9]*.prp"),
						os.path.join(adir, "[0-9]*", "unverified.prp"),
					),
				)
			):
				match = PRPLL_RE.search(entry)
				if match:
					exponent = int(match.group(1))
					entries.setdefault(exponent, []).append((-1, entry))
			for entry in entries.values():
				for j, (num, file) in enumerate(sorted(entry)):
					result = parse_work_unit_prpll(file)
					if result is not None:
						aaresults.append((j, num, file, result))
					else:
						logging.error("Unable to parse the %r save/checkpoint file", file)

		if args.prmers:
			aaresults = aresults["PrMers"] = []
			entries = OrderedDict()
			for entry in glob.iglob(os.path.join(adir, "*m_[0-9]*.ckpt*")):
				match = PRMERS_RE.match(os.path.basename(entry))
				if match:
					exponent = int(match.group(1) or match.group(2) or match.group(3))
					entries.setdefault(exponent, []).append((entry, match.group(4) and int(match.group(4))))
			for exponent, entry in entries.items():
				for j, (file, curve) in enumerate(sorted(entry)):
					result = parse_work_unit_prmers(file, exponent, curve)
					if result is not None:
						aaresults.append((j, -1, file, result))
					else:
						logging.error("Unable to parse the %r save/checkpoint file", file)

		if args.mfaktc:
			aaresults = aresults["mfaktc"] = []
			for file in glob.iglob(os.path.join(adir, "[MW][0-9]*.ckp")):
				if MFAKTC_RE.match(os.path.basename(file)):
					result = parse_work_unit_mfaktc(file)
					if result is not None:
						aaresults.append((0, -1, file, result))
					else:
						logging.error("Unable to parse the %r checkpoint file", file)

		if args.mfakto:
			aaresults = aresults["mfakto"] = []
			entries = OrderedDict()
			for entry in glob.iglob(os.path.join(adir, "M[0-9]*.ckp*")):
				match = MFAKTO_RE.match(os.path.basename(entry))
				if match:
					exponent = match.group(1)
					entries.setdefault(exponent, []).append((1 if match.group(2) else 0, entry))
			for entry in entries.values():
				for j, (num, file) in enumerate(sorted(entry)):
					result = parse_work_unit_mfakto(file)
					if result is not None:
						aaresults.append((j, num, file, result))
					else:
						logging.error("Unable to parse the %r checkpoint file", file)

		if args.primepath:
			aaresults = aresults["PrimePath"] = []
			for file in glob.iglob(os.path.join(adir, "mersenne_tf_checkpoint_M[0-9]*.txt")):
				if PRIMEPATH_RE.match(os.path.basename(file)):
					result = parse_work_unit_primepath(file)
					if result is not None:
						aaresults.append((0, -1, file, result))
					else:
						logging.error("Unable to parse the %r checkpoint file", file)

		if args.proof:
			aaresults = aresults["PRP proof"] = []
			for file in chain.from_iterable(
				map(glob.iglob, (os.path.join(adir, "*.proof*"), os.path.join(adir, "proof", "*.proof*")))
			):
				if file.endswith((".proof", ".proof.tmp")):
					result = parse_proof(file)
					if result is not None:
						aaresults.append((0, -1, file, result))
					else:
						logging.error("Unable to parse the %r proof file", file)

	executor.shutdown()

	for future in futures:
		future.result()

	parsed = OrderedDict()

	for i, (adir, aresults) in enumerate(results.items()):
		if i:
			print()
		print("{}:".format(adir))
		for program, aaresults in aresults.items():
			if len(aresults) > 1:
				print("\t{}:".format(program))
			rows = []
			for j, num, file, result in aaresults:
				rows.append(one_line_status(file, num, j, result))
				if args.json:
					parsed[file] = json_status(file, result, program)
			if rows:
				output_table(rows)
			else:
				print("\tNo save/checkpoint files found for {}.".format(program))

	if args.json:
		with open(args.json, "w") as f:
			json.dump(parsed, f, ensure_ascii=False, indent=4)


if __name__ == "__main__":
	parser = argparse.ArgumentParser(
		description="Read Prime95/MPrime, Mlucas, GpuOwl, PRPLL, PrMers, CUDALucas, CUDAPm1, mfaktc, mfakto and PrimePath save/checkpoint and proof files"
	)
	parser.suggest_on_error = True  # Python 3.14+
	parser.add_argument("--version", action="version", version="%(prog)s 1.0")
	parser.add_argument("-w", "--workdir", default=os.curdir, help="Working directory, Default: %(default)r (current directory)")
	# parser.add_argument("-D", "--dir", action="append", dest="dirs", help="Directories with the save/checkpoint files. Provide once for each directory.")
	parser.add_argument("-p", "--prime95", "--mprime", action="store_true", help="Look for Prime95/MPrime save/checkpoint files")
	parser.add_argument("-m", "--mlucas", action="store_true", help="Look for Mlucas save/checkpoint files")
	parser.add_argument("-g", "--gpuowl", action="store_true", help="Look for GpuOwl save/checkpoint files")
	parser.add_argument("--prpll", action="store_true", help="Look for PRPLL save/checkpoint files")
	parser.add_argument("--prmers", action="store_true", help="Look for PrMers save/checkpoint files")
	parser.add_argument("-c", "--cudalucas", action="store_true", help="Look for CUDALucas save/checkpoint files")
	parser.add_argument("--cudapm1", action="store_true", help="Look for CUDAPm1 save/checkpoint files")
	parser.add_argument("--mfaktc", action="store_true", help="Look for mfaktc save/checkpoint files")
	parser.add_argument("--mfakto", action="store_true", help="Look for mfakto save/checkpoint files")
	parser.add_argument("--primepath", action="store_true", help="Look for PrimePath save/checkpoint files")
	parser.add_argument("--proof", action="store_true", help="Look for PRP proof files")
	parser.add_argument("-l", "--long", action="store_true", help="Output in long format with the file size and modification time")
	parser.add_argument(
		"--check",
		action="store_true",
		help="Verify any checksums, CRCs or residues in save/checkpoint files. Also, calculate the Res64 and Res2048 values from any LL/PRP/CERT savefiles (except PrMers) or version 2 PRP proof files. This may be computationally expensive.",
	)
	parser.add_argument(
		"--jacobi",
		action="store_true",
		help="Run the Jacobi Error Check on LL, Pepin, P-1 and P+1 save/checkpoint files (except PrMers). This may be very computationally expensive.",
	)
	parser.add_argument("--json", help="Export data as JSON to this file")
	parser.add_argument("dirs", nargs="*", help="Directories relative to --workdir with the save/checkpoint or PRP proof files.")

	args = parser.parse_args()

	workdir = os.path.expanduser(args.workdir)
	dirs = [os.path.join(workdir, adir) for adir in args.dirs] if args.dirs else [workdir]

	for adir in dirs:
		if not os.path.isdir(adir):
			parser.error("Directory {!r} does not exist".format(adir))

	if not (
		args.prime95
		or args.mlucas
		or args.cudalucas
		or args.cudapm1
		or args.gpuowl
		or args.prpll
		or args.prmers
		or args.mfaktc
		or args.mfakto
		or args.primepath
		or args.proof
	):
		parser.error("Must select at least one GIMPS program to look for save/checkpoint files for")

	if args.json and os.path.exists(args.json):
		parser.error("File {!r} already exists".format(args.json))

	logging.basicConfig(level=logging.DEBUG, format="%(filename)s: [%(asctime)s]  %(levelname)s: %(message)s")

	main(dirs)
