# The target embedding of a permutation of item blocks

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunSwap`.

For refined data `(B, S, δ, σloc, v, Q)` with item images `J = localImage …` and a permutation
`σ` of the coarse blocks, the comparison of normalized operators on subblocks produces the
target form of the refinement equivalence after the induced inclusions. This module shows that
this map is the cast of `localImageEmbedding` for the `σ`-permuted data. For arrangements whose
items are permuted it identifies the result with the embedding of the item images of the
permuted arrangement.

## Declarations

- `localImage_permuted`: the item images of the permuted data are the permuted item images.
- `refinementSource_inducedBlockMap_heq`: equal refined data, blocks,
  inclusions and arguments give equal refined embeddings.
- `refinementTargetEquiv_localImage_heq`: the target form of the refinement equivalence after
  the induced inclusions of the item images is, up to the cast to the permuted refined datum,
  the refined embedding of the `σ`-permuted item images. Proof:
  `refinementTargetEquiv_eq_inducedCast` (module `RefinementTargetCast`).
- `arr_localImageEmbedding_heq`, `arr_localImage_heq`, `arrCentre_heq`: for arrangements
  `A'` whose items are those of `A` permuted by `τ`, the embedding, the item images and the
  centres of `A'` are those of `A` permuted by `τ`.
- `arr_permutedBlocks_localImage_heq`, `exists_arr_elem_of_permuted`,
  `exists_permuted_elem_of_arr`: elements of the induced representations correspond along these
  equalities (with `exists_heq_induced`, module `PermutedDataTransport`).
- `pointwise_itemwise_heq`: functions on the item positions of `A` (permuted by `τ`) and of
  `A'` that are item-wise the same function agree.
- `arr_target_heq`: the target form of the item permutation at the item centres is the refined
  embedding of the item images of `A'`.
