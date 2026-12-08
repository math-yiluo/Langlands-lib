# The nearby-cycles model of a strict chart under an extension of the constants

Module `Langlands.Correspondence.Laumon.EndConstantExtensionModel`, namespace
`Langlands.Henniart.Laumon`. It imports
`Langlands.Correspondence.Laumon.EndConstantExtensionBijective` and
`Langlands.Correspondence.Laumon.NearbyCycles`. The second supplies the strict chart
`strictChart ι f`, its generic and special fibres, the nearby-cycles model `traitNearbyModel ι f`
and the Galois automorphisms `strictChartGalois` and its relatives.

Let `k → k₁` be a field extension. Take charts `f : X ⟶ Spec (endRing k)` and
`f₁ : X₁ ⟶ Spec (endRing k₁)`, and a map `g : X₁ ⟶ X` with
`g ≫ f = f₁ ≫ Spec (endRingMap k k₁)`. Base change to the strict target traits
`R^nr`, `R₁^nr` gives the strict charts `X^nr = X ×_T S` and `X₁^nr = X₁ ×_{T₁} S₁`. The maps of
the module `EndConstantExtensionMaps` then induce a morphism of nearby-cycles models
`traitNearbyModelExtensionMap g hg` from the model over `k₁` to the model over `k`. This is how
Laumon's base change square of (2.5.2), Laumon (1987), p. 165, acts on the strict charts on
which the Library computes nearby and vanishing cycles. Here `T`, `S` are the end trait and the
strict trait over `k`, and `T₁`, `S₁` those over `k₁`.

## The morphism of models

- `specMap_comp_specMap_of_comp_eq`: `Spec` of a commutative square of ring maps commutes.
  `specMap_endStrictRingMap_comp` is the instance for the square formed by `endRingMap k k₁`,
  `endStrictRingMap k k₁` and the inclusions `endRing k → R^nr`, `endRing k₁ → R₁^nr`.
- `strictChartExtensionMap g hg : X₁^nr ⟶ X^nr` is `g × Spec (endStrictRingMap k k₁)`. It lies
  over `g` (`strictChartExtensionMap_projection`) and over the map of strict traits
  (`strictChartExtensionMap_structure`).
- `strictTraitGenericPoint_extension` and `strictTraitSpecialPoint_extension`: the maps of strict
  traits, of maximal unramified fields and of strict residue rings commute with the generic and
  special points of the strict traits.
- `strictChartGenericExtensionMap` and `strictChartSpecialExtensionMap` are the induced maps of the
  generic fibres over the scheme map `Spec K₁^nr → Spec K^nr` and of the special fibres over
  `Spec (R₁^nr/(t)) → Spec (R^nr/(t))`. `traitNearbyGenericExtensionMap` is the induced map of
  the geometric generic fibres over `Spec Ω₁ → Spec Ω`. These three base maps are `Spec.map` of
  the ring maps `endUnramifiedMap k k₁ : K^nr → K₁^nr`, `strictResidueMap k k₁ :
  R^nr/(t) → R₁^nr/(t)` and `endClosureMap k k₁ : Ω → Ω₁`. The compatibilities are
  `strictChartGenericExtensionMap_point`, `specMap_algebraMap_endUnramifiedMap` and
  `traitNearbyGenericExtensionMap_comm`.
- `traitNearbyModelExtensionMap g hg` is the morphism of models
  (`NearbyCyclesModel.Hom`) with total map `strictChartExtensionMap`, generic map
  `traitNearbyGenericExtensionMap`, and special map `strictChartSpecialExtensionMap`.

## Isomorphisms

Assume `k` and `k₁` finite.

- `isIso_specMap_endStrictRingMap`, `isIso_specMap_endUnramifiedMap`,
  `isIso_specMap_endClosureMap` and `isIso_specMap_strictResidueMap`: the four maps of the strict
  target traits are isomorphisms after `Spec`. They come from the ring isomorphisms of
  `EndConstantExtensionBijective`.
- `isIso_strictChartExtensionMap`: if the square of `g`, `f₁`, `f` and `Spec (endRingMap k k₁)`
  is Cartesian, the map of strict charts is an isomorphism. Pasting this square with the
  defining square of `X₁^nr` shows that `X₁^nr = X ×_T S₁`. The map to `X^nr = X ×_T S` is then
  the base change of the isomorphism `S₁ ≅ S` (`IsPullback.of_right`, `isIso_fst_of_isIso`).
- `isIso_traitNearbyGenericExtensionMap`: if the map of strict charts is an isomorphism, so is
  the map of geometric generic fibres. The map of generic fibres is the map of pullbacks induced
  by the isomorphisms `strictChartExtensionMap`, `Spec (endUnramifiedMap k k₁)` and
  `Spec (endStrictRingMap k k₁)`, so it is an isomorphism (`pullback.map_isIso`). The map of
  geometric generic fibres is the map of pullbacks induced by it, `Spec (endClosureMap k k₁)` and
  `Spec (endUnramifiedMap k k₁)`, and is an isomorphism for the same reason.

## Galois compatibility

Let `σ` and `σ₁` be Galois automorphisms of the separable generic closures `Ω` over
`endField k` and `Ω₁` over `endField k₁`, with
`endClosureMap k k₁ (σ x) = σ₁ (endClosureMap k k₁ x)` for all `x`. Assume, as the construction of `strictChartGalois` requires, that the induced
automorphisms `strictRingGalois σ` and `strictRingGalois σ₁` of the strict rings fix the images
of the end rings (`hσ`, `hσ₁`). The maps of
strict charts, generic fibres, geometric generic fibres and special fibres then intertwine the
automorphisms induced by `σ₁` and `σ`. These are `strictChartGalois_comp_strictChartExtensionMap`,
`strictChartGenericGalois_comp_strictChartGenericExtensionMap`,
`traitNearbyGenericGalois_comp_traitNearbyGenericExtensionMap` and
`strictChartSpecialGalois_comp_strictChartSpecialExtensionMap`. Each is proved componentwise on
the defining pullbacks from the ring-level compatibilities of `EndConstantExtensionMaps`.
