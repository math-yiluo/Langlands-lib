# Compact profiles and their canonical Jacquet families

Module `Langlands.Global.RankinSelberg.ComplexTwoBlockProfiles`, namespace
`Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockProfiles`. It states no `Prop`-valued
statement. It collects properties of the canonical continued Jacquet family
`ComplexJacquetContinuation.canonicalJacquetFamily μ a l φ hφ : (Fin (r+1) → ℂ) → GL_(r+1)(ℂ) → ℂ`
of a compact profile `φ` of angular weights `l` (`ComplexCompactProfileFamily.IsCompactProfile`).

- `profiles l` is the submodule of compact profiles of weights `l`; `translate_mem_profiles` and
  `span_translates_le_profiles`: right translates of a compact profile are compact profiles.
- `ComplexJacquetContinuation.canonicalJacquetFamily_congr`, `standardVector`, `canonicalJacquetFamily_eq_continued`,
  `canonicalJacquetFamily_eq_continuedJacquet`: the family of `φ` is the linear family
  `continuedJacquetFamilies` applied to the standard vector `standardSection p φ` at any reference
  exponent `p`, and its value at `p` is `continuedJacquet` of that vector.
- `profileFamily μ a l`: the canonical families as a linear map on `profiles l`, using the linearity
  of the standard section in the profile.
- `canonicalJacquetFamily_translate`: the family of `x ↦ φ(x k)` is the right translate by `k` of
  the family of `φ` (`continuedJacquetFamilies_rightTranslation`).
- `canonicalJacquetFamily_mem_model`: the value of the family for the parameter `-a` lies in the
  exact Whittaker model `complexWhittakerModel r (characterList l q) a`
  (`complexJacquetMultiplicityOne`).
- `contMDiff_canonicalJacquetFamily`, `differentiable_canonicalJacquetFamily`: smooth in the group
  variable (`complexJacquetRegularity`) and holomorphic in the exponents.
- `hasUniformSimpleRootBound_empty`, `_mono`, `_union`, `hasUniformSimpleRootBound_of_isCompact`:
  the local uniform logarithmic Iwasawa bounds of `canonicalJacquetFamily_properties` extend to a
  compact set of exponents by compactness. `exists_uniform_height_bound_of_uniformGauge` and
  `exists_uniform_height_bound`: hence `‖W_q(g)‖ ≤ C · complexMatrixHeight(g)^M` uniformly for `q` in
  a compact set (`exists_height_bound_of_uniformGauge` applied to the pointwise supremum).

All results are derived from the Library modules named above; no new literature result is
formalized.
