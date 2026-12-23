# Transporting an enlargement along the base complex

For the Weyl comparison of the local factors in Mœglin–Waldspurger
I.6.3(13), consider two [positive coordinate descriptions](PositiveCoordinates.md)
with actions restricted to the same group. `Positive.Transport` uses a
map of the restricted base complexes and a bijection of the positive
representatives. The coefficient actions must agree, the bijection must
intertwine preimages and signs, and the evaluations of coroots and roots
must be compatible with the maps in degrees zero and one respectively.

`Transport.aux` reindexes the functions on the positive representatives.
`Transport.lift` puts this equivalence alongside the given map in both
degrees. To prove equivariance, the proof reindexes the inversion product
and compares the inverted root values one coordinate at a time. The
differential on the auxiliary group is the identity.

Consequently the auxiliary cochain of a cycle is determined by its point.
When the auxiliary point is one, the cochain is the right term in the
triangular action. This term vanishes on the image of the base differential.
Thus a comparison of the two original components up to a boundary of $u$
gives a comparison of the full cycles up to the boundary of $(u,1)$.
`push_eq` gives this implication with the boundary on the target and
`eq_push` uses $u^{-1}$ to give it with the boundary on the transported
cycle.
