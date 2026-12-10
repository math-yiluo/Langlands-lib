# Adjacent exchanges from exchanges of two blocks

Module `Langlands.Representation.NormalizedIntertwining.AdjacentPairStages`.

The normalized operator of the transposition of two adjacent blocks `j`, `j + 1` is holomorphic
wherever the normalized operator of the exchange of these two blocks alone is. The proof groups
the two blocks into one block of a coarser shape (all other blocks stay single), so that the
transposition becomes the block-diagonal permutation that reverses the merged block and fixes
the others, and then applies `blockDiagonalHolomorphy`.

## Declarations

- `isNormalizedHolomorphicAt_of_heq`: holomorphy of normalized operators transports along
  equalities (`HEq`) of shapes, blocks, permutations and parameters.
- `shape_heq_of_size`, `blocks_heq_of_shape_heq`, `perm_heq_of_length`, `param_heq_of_length`:
  `HEq` criteria for these data along equal shapes.
- `flatten_adjacentMerge_length`, `flattenBlockEquiv_adjacent_val`,
  `adjacentBlockEquiv_flatten_symm`, `flatten_adjacentMerge`: the flattening of the shape with
  the blocks `j`, `j + 1` merged is the original shape.
- `adjacentInnerBlocks`, `adjacentInnerParameter`: the blocks and parameters inside the merged
  blocks; `flattened_adjacentInnerBlocks_heq`, `flat_adjacentInnerParameter_heq` show that they
  flatten to the original blocks and parameter.
- `blockDiagonal_revPerm_heq_swap`: the block-diagonal permutation reversing the merged block
  is the transposition `Equiv.swap j (j + 1)`.
- `adjacentInner_holomorphic_of_ne`: the reversal of a single block is the identity, whose
  normalized operator is holomorphic everywhere (`exists_identity_presentation`).
- `adjacentInner_holomorphic_merged`: the reversal of the merged block is the exchange of a
  two-block datum with the same blocks and parameters.
- `adjacentSwap_isNormalizedHolomorphicAt`: the main result, from the previous lemmas and
  `blockDiagonalHolomorphy`.
