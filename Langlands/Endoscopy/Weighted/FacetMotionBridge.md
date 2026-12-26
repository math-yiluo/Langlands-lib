# Carrying elements and the trivial recharting

Module `Langlands.Endoscopy.Weighted.FacetMotionBridge`.

This file collects facts about `Chart.Carries` (see [FacetMotion](FacetMotion.md))
and about recharting a chart by a geometric point equal to one (`Chart.rechart`,
[FacetRechart](FacetRechart.md)). They let a statement about moves into a conjugate
chart be applied to a chart and itself.

All of them are formal consequences of the definitions of `Chart.Carries`,
`Chart.CarriesTo`, `Chart.rechart`, `Chart.Coordinates`, `Chart.Realizes`,
`Chart.Restricts` and `Chart.PairedTransporters` in the Library. They have no
separate counterpart in the literature.

## Carrying elements and lattices

The two lattice equivalences `Chart.Carries.smul_mem_lattice_iff` and
`Chart.Carries.smul_mem_strict_iff` are given in
[FacetCarryingLattices](FacetCarryingLattices.md).

* `Chart.rationalAdjointEquiv C n`: the adjoint action of a rational point $n$ on
  the rational Lie algebra as an additive equivalence, with inverse the action of
  $n^{-1}$ (additivity is `rationalAdjoint_add`).

## Recharting by one

* `Chart.rechart_one_splitBound`, `Chart.rechart_root_one`,
  `Chart.rechart_point_one`: recharting by `1` leaves the split bounds, the root
  vectors and the torus points unchanged.
* `Chart.carriesTo_of_eq_one`: for a point $m=1$, `C.CarriesTo m v w n` is
  equivalent to `C.Carries v w n`. In the height condition of `CarriesTo` the
  valuation of the character at the point is that of $1$, which is zero; the bounds
  agree by `rechart_one_splitBound`.
* `Chart.Coordinates.rechartOfEq`: for $m=1$, coordinates `f` of `C` are
  coordinates of `C.rechart m` with the same coordinate map, so the two have the
  same lattices, strict lattices and leading maps by definition.
* `Chart.Realizes.rechart_of_eq_one`: for $m=1$, `C.rechart m` realizes every
  transport that `C` realizes. Each of the four conditions of `Chart.Realizes` is
  transported through the three unchanged pieces above and `Chart.rechart_expand`.
* `Chart.restricts_refl` is [the reflexive restriction](FacetNormalization.md)
  `Chart.Restricts.refl`: a chart restricts to itself along `Set.Subset.refl` and
  the identity morphism. The closed immersion is the identity, each torus character
  is matched with itself, and the expansions agree by `insertRoots_refl`.
* `Chart.pairedTransporters_one`: the unit points of any two charts over the same
  root subsystem are paired transporters (`Chart.PairedTransporters`). Both are
  fixed by every Galois element, and for every tame operator both coboundaries are
  $1$. They are written with the unit torus points and the empty reflection word,
  and every torus character takes the value $1$ at the two unit torus points, which
  have the same graded term.
