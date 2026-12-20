# Signed shifts by restricted roots

`ChamberWeight.RootWeightStatement` states two consequences of the chamber
geometry behind Arthur, *The local behaviour of weighted orbital integrals*,
§5, (5.5)–(5.7), pp. 248–249, and Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.5, p. 194 and II.3.2, pp. 281–282.
This is a derived real vector space formulation of the modification of the
height family. It does not assert an orbital integral identity.

Fix a Levi space $a$ and heights $H_P$ whose negatives form a positive
orthogonal set. Write $x_i$ for the orthogonal projection onto $a$ of a root
$\alpha_i$. In the application one chooses one representative of each pair
of opposite restricted roots and takes
$t_i=c_i\log|\chi_i(b)-\chi_i(b)^{-1}|$ when the vector in the exponent is
$c_i x_i$. Here the parameters are arbitrary reals. Repetitions and zero
projections are allowed.

For `moved` the vertex $-H_P$ gains $t_i x_i$ exactly when $\alpha_i\in P$.
The symmetric exponent with spectral parameter divided by two gives the
heights `modified`. They are the heights `moved` translated by the common
vector $\tfrac12\sum_i t_i x_i$. The two choices for a root projecting to
zero have the same effect.

* `RootHullStatement` asserts the family condition for the symmetric
  modification. For nonnegative parameters it also asserts positivity of
  the one-sided vertices and equality of their projected volume with that
  of the convex hull of **all** endpoint choices over all old vertices.
  Indeed, adjacent chambers change only the terms parallel to their wall
  normal. To compare the hulls, a linear functional can use a chamber
  compatible with its weak signs. The old vertex there maximizes the
  functional and the chamber selects a maximizing endpoint of every
  segment at once. Ties impose no constraint on the resulting value.
* `SignedSegmentsStatement` asserts that the modified twisted weight is the
  sum of `SegmentVolume`'s terms `piece` over all subsets of indices. Each
  term uses the Gram volume of the selected projected directions, their
  parameter product and the old volume projected perpendicular to them
  inside the relative space. A dependent selection contributes zero.
  For nonnegative parameters this is the hull formula and the segment
  expansion, using invariance under common translation. For general
  parameters fix a regular spectral direction and use `RayStatement`.
  Both sides are polynomials upon replacing each $t_i$ by $t_i+r$.
  Equality for all sufficiently large $r$ gives equality at zero. This
  argument requires no positivity for the signed modification.

The module states these assertions and does not prove them.
