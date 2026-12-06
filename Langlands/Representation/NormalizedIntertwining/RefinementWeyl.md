# Weyl representatives for refined block permutations

`permutedFlattenBlockEquiv` numbers the inner blocks of the permuted coarse
shape by applying the refined permutation to their original flattened
indices. The numbering preserves sizes and agrees with the lexicographic
order of the target outer and inner indices. `permutedShape_flatten` uses
these sizes to identify the two target shapes.

`permutedFlatten_index` applies the coordinate identity for a size-preserving
lexicographic numbering. For a coordinate described by its outer block,
inner block and position within that inner block, moving the outer block
carries the coordinate to the same position as moving the inner block by the
refined permutation. `refined_blockPermutation` proves the equality on
every coordinate and `refined_weylRepresentative` applies the Tits lift to
that equality.

The coordinate identities express the permutation of whole intervals in
Mœglin–Waldspurger's refinement argument. [Original paper, p. 639](https://numdam.org/item/ASENS_1989_4_22_4_605_0/)
