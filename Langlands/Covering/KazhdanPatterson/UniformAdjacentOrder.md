# Minimal representatives for an adjacent merge of equal blocks

Let `B = BlockShape.uniform m d hd` be the shape of `m` blocks of size `d`.

`uniform_conjugatingShape_eq`: a permutation conjugating the uniform Levi to
another standard Levi preserves block sizes, so the target shape is again `B`.
`exists_uniform_blockPermutation_of_minimal`: a minimal permutation
normalizing the uniform Levi is the block reordering `B.blockPermutation e`,
since it preserves the order of the coordinates within each block.

For the adjacent merge `C = BlockShape.adjacentMerge B k hk` of blocks `k` and
`k + 1`, the collapse has one two-element fibre and all other fibres are
singletons. `uniform_blockPermutation_minimal_adjacentMerge_iff`: the block
reordering by `e` is a minimal representative for `B` and `C` exactly when
`e k < e (k + 1)`. Here `e` lists the source labels in target order, which
fixes the orientation of the surviving adjacent Jacquet terms.

`uniform_adjacentMerge_surviving_word`: let `I` and `J` be root sets with
`kpRootShape I = B` and `kpRootShape J = C`. A minimal representative `w` for
which the blocks of `I` go into those of `J` (`BlocksInto I J w`) conjugates
the Levi of `I` to the standard Levi of `conjugateRoots I w`. That shape is
uniform by the first statement, so `conjugateRoots I w = I`. Minimality on the
coarse blocks then implies minimality on the uniform sub-blocks. Hence
`w = B.blockPermutation e` with `e k < e (k + 1)`.
