# Perverse comparison and orbit values

The finite Fourier equations in `OrbitExpansion` concern **all** characters
of the class group. For `OrbitValues` one also needs a description of the
table at a specified family of characters. This module derives that
description from the comparison of character summands on an open.

`WeilTrace.OpenCharacterAt` places a character stalk and a family of fine
summands at a common rational point of a base $X$ over the finite field $k$.
The ordinary stalks of a complex $K$ realize the indicated character of
translation on compact cohomology as in `CharacterStalk`. The hypothesis
`OpenSum` compares $K$ with the twisted sum of the fine summands by a
perverse comparison on an open and absence of boundary subquotients. The
traces of the fine summands at the point have prescribed complex values.
`OpenCharacter` allows a choice of such a base.

For a character $\chi$, the theorem `OpenCharacter.trace` calculates the
image under $j$ of the alternating trace of the Frobenius restrictions as
$$\sum_b |k|^{m_b} f_b,$$
where $m_b$ is the twist exponent and $f_b$ the fine trace. Indeed,
`CharacterStalk.trace` identifies the character trace with the arithmetic
trace of $K$. Apply `OpenSum.map_trace_one` at the same point and insert
the fine values.

`InvariantCut.orbitValues_of_perverse` takes the scale, class indexing,
face orbit data and compatible fixed groupoid presentations of
`OrbitExpansion.ofScheme`, with $q=|k|$. It asks for `OpenCharacter` at
the arithmetic characters attached to the indicated family $\psi_i$.
The summand sets, exponents and fine traces may depend on $i$. Choose the
Frobenius restrictions for all characters by `arithmetic_expansion` and
use `OrbitExpansion.ofScheme` for the table of their alternating traces.
The preceding calculation at each $\psi_i$ gives the required value. The
result is conditional on the geometric presentations and comparisons.
