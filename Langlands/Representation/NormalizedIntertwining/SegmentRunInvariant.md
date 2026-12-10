# The embedding of an arrangement into a permuted segment datum

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunInvariant`.

Let `δ`, `λ(t)` be the blocks and exponents of the segment datum (`segmentBlocks`,
`segmentParameter`). For an arrangement `A` and a permutation `z` of the segment positions that
puts at every position of the flattened arrangement the member of `A` there, the induced
representation of the item images (`localImage`, module `RefinedLocalImage`) embeds into
`I(z δ, z λ(t))`: `localImageEmbedding` of the arrangement at the item centres, followed by the
cast along the equality of the two data. The module defines the *items invariant*
(`SegmentRunInvariant`), the statement carried along the moves of the surjectivity argument of MW
§I.8, Lemma (ii).

## Declarations

- `arrPerm`, `arrPerm_spec`: the permutation of the segment positions that puts at every
  position of the flattened arrangement the member of the arrangement there.
- `arrTarget_shape_eq`, `arrTarget_blocks_heq`, `arrTarget_param_heq`: the flattened data of
  the reversed items are the data `z δ`, `z λ(t)`.
- `arrEmbedding` (with `arrEmbedding_injective`, `arrChart`,
  `compactRestriction_arrEmbedding`): the embedding of the item images into
  `I(z δ, z λ(t))`, injective and realized by one map of compact charts.
- `arrTarget_shape_eq_nested`, `arrTarget_blocks_heq_nested`, `arrTarget_refinedParameter_heq`,
  `arrNestedEmbedding` (with `arrNestedEmbedding_injective`, `arrNestedChart`,
  `compactRestriction_arrNestedEmbedding`): the same for a nested permutation `z = y w₁`, with
  target `I(y (w₁ δ), y (w₁ λ(t)))`.
- `SegmentRunInvariant t₀ y hzy`: there is a restricted normalized presentation `X` of
  `N(y, w₁ δ, ·)` along `t ↦ w₁ λ(t)`, regular at `t₀`, whose numerators take values in the
  image of `arrNestedEmbedding` at every `t`, and whose value at `t₀` maps onto that image.
