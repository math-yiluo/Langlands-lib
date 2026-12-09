# Proof that the direct-image comparison for relative projective space is local on the base

`projectiveSpaceComparisonLocalization` proves `ProjectiveSpaceComparisonLocalizationStatement`
(module `ProjectiveSpaceComparisonLocalization`). Let `Y` be a complex scheme, `π : ℙⁿ_Y ⟶ Y`
the projection and `F` a module on `ℙⁿ_Y`. Let `U` be any affine open of `Y`, viewed as a
complex scheme through `U ⟶ Y ⟶ Spec ℂ`, and let `F_U` be the pullback of `F` along
`ℙⁿ_U ⟶ ℙⁿ_Y`. Suppose the comparison `(π_{U*} F_U)ᵃⁿ ⟶ π_Uᵃⁿ_* (F_Uᵃⁿ)` is invertible for every
such `U`. Then the comparison `(π_* F)ᵃⁿ ⟶ πᵃⁿ_* (Fᵃⁿ)` is invertible.

The proof does not use the hypotheses that `Y` is reduced and locally of finite type.

## Strategy

The comparison is a morphism of sheaves of modules on `Y(ℂ)`. The proof uses
`isIso_of_forall_exists_sectionsBijectiveOn` (module `SheafOfModulesSectionsBijective`), so it is
enough to give each complex point an open neighbourhood over whose open subsets the comparison
is bijective on sections. For a complex point `y`, choose an affine open `U` of `Y` that contains
the scheme point of `y` (`exists_isAffineOpen_mem_and_subset`). The neighbourhood is `U(ℂ)`,
that is `complexZariskiOpen Y U`.

## The square of open immersions

`complexModuleDirectImageComparison_sectionsBijectiveOn_of_square` is the core of the proof.
Consider a commutative square `π' ≫ j = j' ≫ π` of complex schemes with `π : X ⟶ Y` and
`π' : X' ⟶ Y'`, where `j : Y' ⟶ Y` and `j' : X' ⟶ X` are open immersions. Suppose the preimage
under `π` of the image of `j` lies in the image of `j'`, and the comparison for `π'` is
invertible at `G = j'^* F`. The lemma concludes that the comparison for `π` at `F` is bijective
on sections over the opens inside `Z`, the complex points of the image of `j`.

Write `c_f` for the comparison of `f` and `η : F ⟶ j'_* G` for the unit of `j'^* ⊣ j'_*`.
The proof has four steps.

1. By `complexModuleDirectImageComparison_comp`, the comparison for `π' ≫ j` at `G` is a
   composite of three maps:
   - `c_j` at `π'_* G`;
   - `jᵃⁿ_*` applied to `c_{π'}` at `G`;
   - a composition isomorphism of direct images.

   The first map is bijective over the opens inside `Z` by
   `complexModuleDirectImageComparison_app_sectionsBijectiveOn` (module
   `ComplexModuleOpenRestriction`). The second is invertible by hypothesis, and the third is an
   isomorphism. So the composite is bijective over the opens inside `Z`.
2. Since `π' ≫ j = j' ≫ π`, the same holds for the comparison of `j' ≫ π` at `G`
   (`SectionsBijectiveOn.complexModuleDirectImageComparison_congr`). By the composition formula
   again, that comparison is a composite of three maps:
   - `c_π` at `j'_* G`;
   - `πᵃⁿ_*` applied to `c_{j'}` at `G`;
   - a composition isomorphism.

   Take an open `W` inside `Z`. Its preimage under `πᵃⁿ` lies in the complex points of the image
   of `j'`, by `complexZariskiOpen_mem_map` and the assumption on the images. So `c_{j'}` is
   bijective over that preimage, and its direct image is bijective over `W`. Cancelling the last
   two factors shows that `c_π` at `j'_* G` is bijective over the opens inside `Z`.
3. The unit `η` is bijective over the opens inside the image of `j'`
   (`pullbackPushforwardAdjunction_unit_sectionsBijectiveOn`). It is therefore bijective over
   the opens inside the preimage of the image of `j`. Hence `(π_* η)ᵃⁿ` is bijective over the
   opens inside `Z`, and `πᵃⁿ_* (ηᵃⁿ)` is too. This uses `SectionsBijectiveOn.schemePushforward`,
   `SectionsBijectiveOn.analytification` and `SectionsBijectiveOn.complexModulePushforward`.
4. Naturality of `c_π` along `η` gives `(π_* η)ᵃⁿ ≫ c_π (j'_* G) = c_π F ≫ πᵃⁿ_* (ηᵃⁿ)`. By
   steps 2 and 3 the left side is bijective over the opens inside `Z`. Cancelling `πᵃⁿ_* (ηᵃⁿ)`
   then shows that `c_π F` is bijective over the opens inside `Z`.

## Relative projective space

To apply the lemma, take `Y' = Over.mk (U.ι ≫ Y.hom)`, `j = Over.homMk U.ι`, `X = ℙⁿ_Y` and
`X' = ℙⁿ_U`. The map `j'` is `complexProjectiveSpaceOpenMap n Y U`: the morphism
`projectiveSpaceOverMap n U.ι` with its compatibility with the maps to `Spec ℂ`, which follows
from `projectiveSpaceOverMap_fst`.

- The square commutes by `projectiveSpaceOverMap_fst`.
- `j'` is an open immersion. The square of `isPullback_projectiveSpaceOverMap` is cartesian, and
  open immersions are stable under base change (`MorphismProperty.of_isPullback`).
- `complexProjectiveSpaceOpenMap_opensRange` shows that the preimage of `U` in `ℙⁿ_Y` lies in the
  image of `j'`. By `IsPullback.isoPullback`, `j'` is the first projection of the pullback of
  `U.ι` along the structure morphism of `ℙⁿ_Y`, up to isomorphism. The image of that projection
  is the preimage of `U` (`IsOpenImmersion.range_pullbackFst`).

The image of `U.ι` is `U` (`Scheme.Opens.opensRange_ι`). So the lemma gives bijectivity over the
opens inside `complexZariskiOpen Y U`, which contains `y`.
