# The target equivalence of a refinement as a cast

Module `Langlands.Representation.NormalizedIntertwining.RefinementTargetCast`.

`refinementTargetEquiv` refines the induction for a permuted coarse datum and transports the
result to the permuted refined datum. This module identifies the transport with `inducedCast`
along the same equalities. Hence the target equivalence is `inducedCast` after
`refinementSourceEquiv` for the permuted coarse datum.

## Declarations

- `permutedFlatten_coefficient_reindex_cast`: the reindexing of block tensors along the
  flattening of a permuted shape is the cast of block tensors (`blockTensorCast_tprod` on pure
  tensors).
- `refinementTargetCoefficientEval_eq_cast`: the target coefficient map is the cast of the
  coefficient map of the permuted coarse datum.
- `refinementTargetEquiv_eq_inducedCast`: the target equivalence is `inducedCast` composed with
  the source equivalence of the permuted coarse datum. Both sides are compared pointwise with
  `induced_ext` (module `PermutedDataTransport`), using `refinementTargetEquiv_eval`, `refinementSourceEquiv_eval` and
  `inducedCast_eval`.
