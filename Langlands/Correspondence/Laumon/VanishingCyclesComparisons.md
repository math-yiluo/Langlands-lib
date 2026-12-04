# Isomorphisms of vanishing cycles on strict charts

`vanishingCyclesIsoOfIso` compares the vanishing cycles of isomorphic
complexes. `nonempty_vanishingCyclesPullbackIso` shows that the pullback of
the vanishing cycles along the map of strict special fibres is isomorphic to
the vanishing cycles of the pulled-back input, for a weakly étale map of
arithmetic charts over the same trait. This is the pullback comparison used
in Laumon (1987), Lemme (2.4.2.1),
printed p. 162. [Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## The triangle comparison

`chosenCoconeObj₃IsoOfCommSq` is a statement about triangulated categories.
Let `F` be a triangulated functor, `u` an arrow of its source and `u'` an
arrow of its target. Let `a` and `b` be invertible maps with
`F u ≫ b = a ≫ u'`. Then the image under `F` of the third vertex of the
chosen distinguished triangle on `u` is isomorphic to the third vertex of the
chosen triangle on `u'`. The isomorphism is the third component of the
isomorphism of distinguished triangles that extends `a` and `b`
(`isoTriangleOfIso₁₂`).

## Isomorphic inputs

`chartVanishingCyclesIsoOfIso` treats an isomorphism of complexes on the
strict chart. Naturality of the specialization map gives a commutative
square of specialization arrows whose vertical maps are invertible, and the
isomorphism of their distinguished triangles identifies the third vertices.
`vanishingCyclesIsoOfIso` applies this to the strict restriction of an
isomorphism of complexes on the arithmetic chart.

## Weakly étale pullback

`isIso_pullbackExchange_traitNearbyModelMap_of_weaklyEtale` proves that the
pullback exchange of nearby cycles for the induced map of strict-chart models
is invertible. The map of strict charts is weakly étale as a base change of
the given map, and the geometric generic fibres form a Cartesian square.

`nonempty_chartVanishingCyclesPullbackIso` applies the triangle comparison to
the pullback along the map of strict special fibres. The comparison of the
two special restrictions and the exchange of nearby cycles are the two
invertible maps. The specialization map commutes with them by
`chartSpecialization_pullbackExchange`.
`nonempty_vanishingCyclesPullbackIso` composes this with the composition of
pullbacks, which identifies the strict restriction of the pulled-back complex
on the arithmetic chart with the pullback of its strict restriction.

The two pullback comparisons assert that an isomorphism exists. The same
construction written as a definition exceeds the kernel's default heartbeat
limit.
