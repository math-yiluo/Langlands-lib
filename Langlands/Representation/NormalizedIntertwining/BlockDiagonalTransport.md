# The target of a block-diagonal permutation in stages

Let `w = blockDiagonalPermutation B S σ`, with blocks `δ g` of the inner shapes `S g`, and let
`S' = blockDiagonalRefinement B S σ` be the permuted inner shapes `permutedShape (S g) (σ g)`.
The target of `w` on the flattened datum is the permuted datum
`(permutedShape (B.flatten S) w, permutedBlocks w δ, permutedParameter w s)`. This module
identifies it with the flattened datum of the permuted inner data and transports the
intertwining integral of `w` to induction in stages.

## Casts along equalities of block shapes

For an equality `h : B = D` of block shapes and heterogeneously equal blocks and parameters:

- `blockTensorCast` is the induced linear equivalence of block tensors, with
  `blockTensorCast_tprod` on pure tensors;
- `inducedCast` is the induced equivalence of the induced representations, and
  `inducedCast_eval` says that it acts on values by `blockTensorCast`;
- `blocks_heq_of_cast` and `params_heq_of_cast` produce the heterogeneous equalities from
  pointwise ones along `Fin.cast`.

## The permuted target

- `blockDiagonal_target_shape`: `B.flatten S' = permutedShape (B.flatten S) w`
  (`permutedShape_flatten_blockDiagonal`).
- `blockDiagonal_target_blocks_heq` and `blockDiagonal_target_params_heq`: the flattened
  permuted inner blocks and the flattened permuted inner parameters agree with
  `permutedBlocks w` and `permutedParameter w`. At `e ⟨g, j⟩` both sides are `δ g ((σ g)⁻¹ j)`
  and `u g ((σ g)⁻¹ j)`, since `w⁻¹ (e ⟨g, j⟩) = e ⟨g, (σ g)⁻¹ j⟩`.
- `blockDiagonalTargetCast u` is the resulting identification of `I(flattened S' data)` at
  the flattened permuted parameters with the target of `w` at `flatParameter u`.
- `blockDiagonal_reindex_flatten`: reindexing the flattened tensor of a pure tensor `⊗_g y_g`
  by `w` gives, after `blockTensorCast`, the regrouped tensor of the inner tensors reindexed
  by the `σ g`. The proof regroups both sides through
  `FiniteTensor.sigmaRegroupLinearEquiv` and compares pure tensors factor by factor.

## The integral in stages

`blockDiagonal_integral_inStages`: let `μ` be a σ-finite measure on the field, for which the
field is a Borel space, let the `δ g j` be admissible, let `A g` be the intertwining integrals
of the `σ g` at `u g` and `Af` the intertwining integral of `w` at `flatParameter u`. Then for
every section `F'` of the outer induction, at parameter `0`, of the inner inductions,

`Af (coarseStagesEquiv F') = blockDiagonalTargetCast u (coarseStagesEquiv' (Ind(A) F'))`,

where `Ind(A) = inducedBlockMap (fun g => A g) 0` and `coarseStagesEquiv'` is induction in
stages for the permuted inner data. Both sides are compared by compact restrictions
(`compactRestriction_injective`): the value of the left side at `k` is
`blockDiagonal_integral_value` (module `BlockDiagonalIntegral`), and the value of the right
side is computed by `inducedCast_eval`, `coarseStagesEquiv_eval` and
`inducedEval_inducedBlockMap`; the two tensors agree by `blockDiagonal_reindex_flatten`.
