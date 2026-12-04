# Nearby stalks along weakly étale chart maps

Nearby cycles commute with weakly étale pullback, because the derived direct
image along the generic inclusion satisfies weakly étale base change. This
file applies the general exchange statement
`NearbyCyclesModel.Hom.isIso_pullbackExchange_of_weaklyEtale` to the
strict charts of schemes over the base `Spec A`.

A morphism `u : X₁ ⟶ X₂` with `u ≫ f₂ = f₁` induces the map of strict charts
`strictChartMap`, which is a base change of `u`. `weaklyEtale_strictChartMap`
records that this map is weakly étale when `u` is.
`isIso_pullbackExchange_traitNearbyModelMap_of_weaklyEtale` then follows from
the cartesian square of geometric generic fibres
`isPullback_traitNearbyGenericMap`.

`chartNearbyStalkPullbackIso` is the resulting isomorphism of nearby stalks.
For a complex `B` on `X₂` and a geometric point `w` of the strict special
fibre of `X₁`, it identifies the stalk at `w` of the nearby cycles of `Lu^* B`
with the stalk of the nearby cycles of `B` at the image of `w`. It composes
the composition isomorphisms of derived pullback, the inverse of the pullback
exchange, and the composition isomorphism at the point.
`isZero_chartNearbyStalk_pullback_of_weaklyEtale` is its consequence for
vanishing stalks.

`rationalStrictChartPoint_comp_strictChartSpecialMap` computes the image of the
lift of a rational special point: it is the lift of the image point.
`rationalStrictChartPoint_congr` replaces the point by an equal one.

The weakly étale pullback exchange is the isomorphism in [Comparisons for vanishing cycles](VanishingCyclesComparisons.md).
