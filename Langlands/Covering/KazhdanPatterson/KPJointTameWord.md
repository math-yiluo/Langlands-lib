# Tame orbital matching for compact Hecke words

At a finite place `v`, `KPTraceCoverData.compactLinearWord` starts from the
indicator of the integral subgroup. It applies an ordered list of standard
Hecke operators or their adjoints, using `kpTraceLinearCoordinate` to place
the translations in the completion used for orbital integrals.

For rank at least two at a tame place, `tameCompactWordMatch` gives
`kpTraceFiniteMatch` for this function and the corresponding list of covering
tests applied to the inverse coefficient character on the translates of the
split compact subgroup, extended by zero. The covering Haar measure and compact
open subgroup must satisfy the hypotheses in the theorem. The result assumes
`KPSphericalOrbitalTransferStatement`.

The proof derives the compact version from `tameWordMatch`. It chooses an
unramified extension of the coefficient character to the covering center,
pulls it back along the scalar power lift, and uses the two characters to
construct spherical functions on the central translates of the compact
subgroups. For the product $a$ of the determinant classes of the ordinary
letters, `KPHeckeIntegralIdentity.degreeCut` preserves matching upon restriction
to $a$ and $a^n$, respectively. Transporting the covering cut through the local
equivalence amounts to composing its degree map with the inverse equivalence.
The identities `kpJointDegreeCut.standardLinear` and `standardCover` move these
restrictions to degree one on the original spherical functions, where
`linearUnit` and `coverUnit` give the two compact units. Thus the final tests
are independent of the auxiliary extension.
