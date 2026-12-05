# Invertibility of the maps induced by an automorphism of the end trait

Let `ν` be an endomorphism of the end ring with compatible extensions `νs`,
`νK`, `νΩ`, `τ`. Let `g` be an endomorphism of a chart `f : X → Spec(endRing k)`
lying over `Spec ν`. The module `Langlands.Correspondence.Laumon.LocalFourierBaseChange`
defines the induced endomorphisms of the following schemes:

- the strict chart (`traitEndStrictChart`, `g × Spec νs`),
- its special fibre (`traitEndSpecial`),
- the generic fibre over `K^nr` (`traitEndGeneric`),
- the geometric generic fibre (`traitEndGeometricGeneric`).

It also defines the endomorphism `traitEndModelHom` of the nearby-cycles model.
This file proves that these maps are invertible when `g` is and the ring maps
are bijective.

- `isIso_spec_map_ofHom_of_bijective`: `Spec` of a bijective ring homomorphism
  is an isomorphism, since the homomorphism is an isomorphism of commutative
  rings.
- `isIso_traitEndStrictChart`, `isIso_traitEndSpecial`, `isIso_traitEndGeneric`,
  `isIso_traitEndGeometricGeneric`: each map is a map of fibre products induced
  by isomorphisms of the factors, so it is an isomorphism (`pullback.map_isIso`).
- `isIso_traitEndModelHom_pullbackExchange`: the pullback exchange of nearby
  cycles along `traitEndModelHom` is an isomorphism. The model endomorphism is
  an isomorphism on total spaces and on geometric generic fibres. So its square
  of geometric generic fibres over total spaces is cartesian
  (`IsPullback.of_horiz_isIso`), and
  `NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isOpenImmersion` applies.
- `isIso_localFourierProductMap`: the endomorphism `ν × ν` of
  `T ×_k T'` (`localFourierProductMap`) is an isomorphism when `ν` is bijective.

Together with `Langlands.Correspondence.Laumon.TraitEndRingBijective`, these
results apply to the reflection `t ↦ −t` of the end trait (the map `a` of
Laumon (1987), printed p. 163).
