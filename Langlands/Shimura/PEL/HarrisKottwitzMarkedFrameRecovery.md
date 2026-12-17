# Recovering a fixed point from its marked frame

Fix rational away and crystalline comparisons for a virtual object $Z_0$ in
a regular fibre. Use a finite Dieudonné source equipped with coherent duality.
`MarkedFrame.eq_of_mark` shows that a given pair of local frames can mark at
most one point in the geometric isogeny class of $Z_0$.

For markings $e$ and $e'$ with equal frames, compose the first rational
marking with the inverse of the second. `MarkedFrame.primeLocalIso` lifts
this comparison on the underlying abelian varieties. Their form similarities
compose, and `primeToPIsoOfCrystalCompatibilities` applies to the result.
Thus `MarkedFrame.tupleIso` also respects the action and carries the second
polarization back to a prime-local unit multiple of the first.

The two transported level orbits agree at `traitAwayPoint`. Postcomposition
with the inverse of the second rational marking gives the required orbit
equality for `tupleIso` by functoriality on Tate modules. The general
construction `isoOfAwayOrbitAt` propagates this equality from one geometric
point over a quasi-separated, connected, locally Noetherian base. It uses
`geometricPathExists`, naturality of transport and the transport equation for
an away level. Applying `eq_of_traitVirtualTuple_iso` to `MarkedFrame.levelIso`
recovers equality of the fixed points.

Suppose also that $Z_0$ comes from a change of the specified virtual
reference. For two marked points, `MarkedFrame.eq_iff_orbitOf_eq` identifies
equality of points with equality of frame orbits. One direction is invariance
under changing a marking. In the other direction `nonempty_of_orbitOf_eq`
puts the first point in the second frame, so uniqueness applies.
`MarkedFrame.isogenyClassEquiv` uses `isogenyClassEquiv_of_frames` to obtain
the parametrization by level orbits **assuming** every frame marks a point
and every point has a marking. These are separate existence hypotheses.
