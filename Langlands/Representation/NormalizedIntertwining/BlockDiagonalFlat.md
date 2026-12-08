# Compact restrictions in stages under variation of the inner parameters

Let `B` be a block shape with refinement `S`, `δ g` blocks of the inner shapes and `u g`
inner parameters, and let `coarseStagesEquiv T B S δ u` be induction in stages
`I(innerBlocks u, 0) ≅ I(flattened δ, flatParameter u)` (module `BlockDiagonalStages`).

- `stagesTensor_eq_of_eval_eq`: two outer tensors of inner sections are equal as soon as
  their `stagesTensorEvaluation` agree at every Levi point whose blocks lie in the maximal
  compact subgroups. The outer tensor is identified with a function on the Levi of `B` by the
  Library's refined induction of tensors (`refinedInductionTensor`, via
  `Induction.FiniteProductTensorBijective`), under which `stagesTensorEvaluation` is evaluation
  followed by the injective regrouping `Parabolic.flattenCoefficientTensor`; such functions are
  determined by their values on the product of the maximal compact subgroups, by the Iwasawa
  decomposition in each block (`exists_parabolic_mul_maximalCompact`) and covariance.
- `innerFlat u u₀ g` is the extension of inner sections from `I(δ g, u g)` to
  `I(δ g, u₀ g)` with the same compact restriction (`extendParameterEquiv`).
- `coarseStages_symm_extendParameter`: let `f` be a section of the flattened induction at
  `flatParameter u` and `f' = extendParameter f (flatParameter u₀)` the section at
  `flatParameter u₀` with the same compact restriction. Then at every `k` in the maximal compact
  subgroup, the value of `coarseStagesEquiv⁻¹ f'` is obtained from the value of
  `coarseStagesEquiv⁻¹ f` by applying `innerFlat u u₀` in every factor. Both sides are
  compared with `stagesTensor_eq_of_eval_eq`. At a Levi point `d` with compact blocks, the value
  of the left side is the value of `f'` at `d k` (`coarseStages_eval_levi`), which is the value
  of `f` at `d k` since `d k` is compact; the right side gives the same tensor because
  `innerFlat` preserves values on compact elements
  (`compactRestriction_extendParameter`).

This is the input for the fact that the compact charts of induction in stages do not depend on
the inner parameters (module `BlockDiagonalCharts`).
