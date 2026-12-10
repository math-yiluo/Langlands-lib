# Images of the inner values on refined data

Module `Langlands.Representation.NormalizedIntertwining.RefinedLocalImage`.

Let `B` be a block shape refined by `S`, with blocks `δ g` of the inner shapes, permutations
`σ g`, real offsets `v g` and rational families `Q g` of `N(σ g, δ g, ·)`. The image `J g` of the
inner value at the real offsets is a block of `B` (`localImage`). The induced representation of
these images embeds into the induced representation of the permuted inner blocks
(`localImageEmbedding`), and the value of the normalized operator of the block-diagonal
permutation factors through this embedding (`blockDiagonal_value_localImage`). Everything is
stated for a general refinement.

## Declarations

- `blockLocalValue`: the value of a rational family of `N(σ, ρ, ·)` at the real exponents `u`,
  as a map between the products induced from them (`twistedProductInduced`), through `yEquiv`.
- `blockImage` (with `isSmooth_blockLocalValue_range`): its range, as a smooth representation.
- `blockImageIncl`, `blockImageQuot` and their injectivity, surjectivity and composition
  (`blockImageIncl_comp_blockImageQuot`): the value factors as a surjection onto its image
  followed by the inclusion.
- `refinedLocalValue_eq_block`: the inner values of `refinedLocalValue` are block values.
- `localImage`, `localImageIncl`, `localImageQuot` (with injectivity, surjectivity and
  `localImageIncl_comp_localImageQuot`): the same for every inner block, as blocks of `B`.
- `inducedBlockMap_comp`: induction of blockwise maps respects composition.
- `localImageEmbedding` (with `localImageEmbedding_injective`): the inclusions induced at the
  outer parameter `μ`, followed by the refinement equivalence.
- `localImageQuotMap` (with `localImageQuotMap_surjective`): the quotient maps induced at `μ`.
- `localImageChart`, `compactRestriction_localImageEmbedding`: one linear map of compact
  charts realizes `localImageEmbedding` at every outer parameter.
- `inducedBlockMap_localImage`: the induced inclusions after the induced quotient maps are the
  induced inner values.
- `inducedCast_eq_of_heq`, `localImageEmbedding_heq`: the embeddings of equal refined data
  agree.
- `blockDiagonal_value_localImage`: the value of the normalized operator of the block-diagonal
  permutation on the image of the refinement equivalence is `localImageEmbedding` after
  `localImageQuotMap`. Proof: `blockDiagonal_value_refinedSource` and
  `inducedBlockMap_localImage`.
