# Morphisms and subsheaves of lisse sheaves over a field

Module `Langlands.Correspondence.Laumon.FieldLisseMorphisms`.

Let `K` be a field with separable closure `Ω`. The monodromy at the geometric point
`fieldGeometricPoint K Ω` identifies arithmetic lisse `ℚ̄_ℓ`-sheaves on `Spec K` with continuous
finite-dimensional representations of `Ω ≃ₐ[K] Ω` (Laumon 1987, (2.1.2)–(2.1.2.1), p. 152;
in the Library `ladicFieldMonodromyStatement`, built from `fieldMonodromy_isEquivalenceAt` of the
module `FieldMonodromyLadic` and the homeomorphism `fieldGaloisToAut_isHomeomorph`). This module
collects the consequences of that equivalence used to pass between lisse sheaves and their stalks.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Stalk maps

- `fieldLisseStalkMap_comp`, `fieldLisseStalkMap_id`, `fieldLisseStalkMap_zero`: the stalk map
  `lisseStalkMap` of the module `FieldMonodromy` is functorial and sends zero morphisms to zero
  (the weil-conjectures lemmas `ProEtale.lisseStalkMap_comp`, `ProEtale.lisseStalkMap_id` and
  `IsEquivalenceAt.lisseStalkMap_eq_zero` at `fieldGeometricPoint K Ω`).
- `lisseStalkMap_fieldMonodromy`: stalk maps intertwine the monodromy representations
  (`LisseMonodromy.rep_naturality`).

## Morphisms and isomorphisms from stalks

- `fieldLisseHom_ext`: a morphism of lisse sheaves on `Spec K` is determined by its stalk map.
- `exists_fieldLisseHom`: every equivariant linear map of stalks is the stalk map of a morphism;
  this is `IsEquivalenceAt.full_comp` along the surjection `fieldGaloisToAut K Ω`.
- `symm_fieldMonodromy_of_equivariant`: the inverse of an equivariant linear equivalence is
  equivariant.
- `fieldLisseIsoOfLinearEquiv` and `fieldLisseIsoOfEquiv`: the isomorphism of lisse sheaves whose
  stalk map is a given equivariant linear equivalence, or a given equivalence of monodromy
  representations; `lisseStalkMap_fieldLisseIsoOfLinearEquiv_hom` and
  `lisseStalkMap_fieldLisseIsoOfEquiv_hom` record its stalk map. Its inverse is the morphism with
  the inverse stalk map; both composites are identities by `fieldLisseHom_ext`.
- `lisseStalkMap_bijective_of_isIso`, `fieldMonodromyEquivOfIso` (with
  `fieldMonodromyEquivOfIso_apply`) and `fieldMonodromyEquivOfBijective`: an isomorphism of lisse
  sheaves, or a morphism with bijective stalk map, gives an equivalence of the monodromy
  representations whose underlying map is the stalk map.

## Monomorphisms, subsheaves and retracts

- `mono_iff_injective_lisseStalkMap`: a morphism of lisse sheaves on `Spec K` is a
  monomorphism exactly when its stalk map is injective (`IsEquivalenceAt.injective_of_mono` and
  `IsEquivalenceAt.mono_of_injective`, the latter for the locally Noetherian scheme `Spec K`).
- `exists_fieldLisseSubsheaf`: every subspace of the stalk stable under `Ω ≃ₐ[K] Ω` is the image
  of the injective stalk map of a morphism of lisse sheaves (`IsEquivalenceAt.exists_hom_range_eq`;
  stability under the Galois group and under the automorphisms of the fibre functor agree because
  `fieldGaloisToAut K Ω` is surjective).
- `exists_fieldLisseRetract`: if a stable subspace `U` has a stable complement `U'`, there are
  `i : G' ⟶ G` and `p : G ⟶ G'` with `i ≫ p = 𝟙`, the stalk map of `i` injective with image `U`,
  and the stalk map of `p` zero on `U'`. The morphism `i` comes from `exists_fieldLisseSubsheaf`;
  `p` is the morphism whose stalk map is the projection onto the image of `i` along `U'`
  (`LinearMap.linearProjOfIsCompl`), which is equivariant because `U` and `U'` are stable.
