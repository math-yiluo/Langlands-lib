# Coefficient maps that factor through trivial transitions

`Langlands/Geometry/EtaleInverseImageTrivialFactors.lean`, namespaces
`Langlands.Geometry.EtaleInverseImage` and
`Langlands.Geometry.EtaleGeometricDiagram.CoefficientDiagram`.

Coherence lemmas for the inverse image functors `inverseImage f R` on étale sheaves of
`R`-modules (`Langlands.Geometry.EtaleInverseImage`), with their composition comparisons
`inverseImageComp`, identity comparisons `inverseImageId` and equality comparisons
`inverseImageCongr`. The main lemma, `comp_eq_of_trivial_factors`, computes a coefficient map
`σ^* A ≫ B` of a composite of two transitions in a coefficient diagram when the same composite
also factors through transitions along identity maps whose coefficient maps are known. It is
used to identify the coefficient maps of deck transformations in
`Langlands.Shimura.PEL.HarrisTaylorCMNormalReverseGeometric`.

## Declarations

- `inverseImageCongr_hom_app_trans` (with a `reassoc` form): successive equality comparisons
  compose to the equality comparison of the composite equality.
- `inverseImageCongr_hom_app_eq`: equality comparisons along two proofs of the same equality agree.
- `inverseImageComp_id_target_app`, `inverseImageComp_id_source_app`: the components of
  `inverseImageComp R (𝟙 X) f` and of `inverseImageComp R f (𝟙 Z)`, expressed through
  `inverseImageId` and `inverseImageCongr`.
- `comp_eq_of_trivial_factors`: let `A : π^* F_i ⟶ F_j` and `B : σ^* F_j ⟶ F_j` be coefficient
  maps along `π : Y ⟶ X` and `σ : Y ⟶ Y`, and `D_ab` the coefficient map of a composite arrow
  along `χ = σ ≫ π`. Suppose the same composite also factors as a transition `A'` along
  `ψ : X ⟶ X`, then a transition `D_ar` along `ι' = ρ ≫ π`, where `D_ar` itself is `A` followed
  by a transition `D_r` along `ρ : Y ⟶ Y`; these are the hypotheses `h1`, `h2`, `h3`, the
  composition laws of a coefficient diagram for the three composites. If `ψ = 𝟙 X` with `A'` the
  identity comparison, and `ρ = 𝟙 Y` with `D_r` equal to `c` times the identity comparison, then
  for `h : σ ≫ π = π`,
  `σ^* A ≫ B = c • (inverseImageComp R π σ ≫ inverseImageCongr R h ≫ A)` (at `F_i`).
- `squareInverseImageIso`: the comparison `squareInverseImageMap` of
  `Langlands.Geometry.EtaleCoefficientDiagramPullback` for a commuting square
  `p₂ ≫ f = f' ≫ p₁`, as an isomorphism `f'^* p₁^* M ≅ p₂^* f^* M` built from two
  `projectionInverseImageIso` isomorphisms; `squareInverseImageIso_hom` identifies its forward map.
- `CoefficientDiagram.map_eq_of_eq`: for equal arrows `x = y` of the index category of a
  coefficient diagram `D`, `D.map x` is the equality comparison of the inverse images followed by
  `D.map y`.

## Proofs

The comparison lemmas follow by substituting the equalities (`inverseImageCongr_refl`) or by
evaluating the unit laws `inverseImageComp_id_target` and `inverseImageComp_id_source` of
`Langlands.Geometry.EtaleInverseImageCoherence` at a sheaf.

`comp_eq_of_trivial_factors`. After substituting `ψ = 𝟙`, `ρ = 𝟙`, `A'`, `D_r` and the
equalities `e2`, `e3`, hypothesis `h3` with `inverseImageComp_id_source_app` and the naturality
of `inverseImageId` gives `D_ar = c • (inverseImageCongr ≫ A)` after cancelling the isomorphism
`inverseImageId` on the left (`Iso.cancel_iso_hom_left`). Hypothesis `h2` with
`inverseImageComp_id_target_app` similarly gives `D_ab = inverseImageCongr ≫ D_ar`. Substituting
both into `h1` and combining the equality comparisons with `inverseImageCongr_hom_app_trans`
gives the claim.
