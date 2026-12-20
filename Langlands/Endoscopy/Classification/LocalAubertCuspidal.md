# First Jacquet modules at a reduced parameter

In the last reduction of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Proposition 5.1.2,
§§5.2–5.3, the proof needs the supercuspidal case. This module separates
the consequence of the generator criterion in Theorem C.4.3 from the
representation-theoretic tests needed to recognize that case.

`JacquetSpectrum.Alternates` requires distinct blocks, value $-1$ at
length two and, for each $(\rho,d)$ with $d>2$, a block $(\rho,d-2)$
with a different value. `AubertFamily.Entry.alternates` derives these
conditions for a discrete reduced entry when an injection of base classes
identifies its good blocks with the full multiset in the spectrum and the
generator values agree. Distinctness gives multiplicity one. Opposite
values are unequal since their squares are one.

For any such block of length at least two carrying `Top` data,
`Alternates.first_zero` applies `Top.vanishing_iff` and `Top.none_iff`.
The full power is the first power by multiplicity one. Thus the Jacquet
operator kills the basis element of the representation.

`JacquetSpectrum.Tests` supplies the top packet formula at simple blocks
of length at least two and `DetectsFirst`, which relates the operator at a
present block to actual GL occurrences on maximal proper parabolics. It
also assumes strict positivity of the exponents of all occurrences up to
determinant twist, attachment to a base class with half-integral exponent,
and membership of the corresponding block. For an occurrence at $x$,
`Alternates.no_twist` uses these assumptions to obtain an integer
$d=2x+1\ge 2$. Detection would contradict `first_zero` at this block.

`Alternates.cuspidal` concludes `IsCuspidalFor` for a specified family of
parabolic decompositions, assuming that any nonzero Jacquet module in the
family gives such an occurrence at some maximal proper parabolic. This
last implication, the tests and the coverage of the desired parabolics by
the family remain inputs to an application.
