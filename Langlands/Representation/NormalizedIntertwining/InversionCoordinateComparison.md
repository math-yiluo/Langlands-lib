# Matrix coordinates of the intertwining integral

The domain \(N_\sigma\) in the standard intertwining integral of Mœglin and
Waldspurger consists of the matrices supported off the diagonal in the
target-side inversions. See §I.1 of
[*Le spectre résiduel de GL(n)*](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/).
The module expresses this description in the matrix indices of the Library's
`inversionRadical`.

`inversionCoordinateEquiv` replaces a block pair and its two within-block
indices with the corresponding row and column. The inverse coordinate
permutation preserves the order within each block, so a matrix inversion
identifies an inverted pair of distinct blocks. The entry formula
`inversionRadical_apply_coordinate` uses this bijection above the block
diagonal and the identity matrix on and below the block diagonal.

`inversionCoordinatesCongr` identifies two coordinate sets by their common
matrix entries when the two permutations induce the same permutation of
matrix coordinates. The entry formula identifies the radical matrices under
this relabelling. The Weyl representatives agree because both are the Tits
lift of that permutation, and `measurePreserving_inversionCoordinatesCongr`
applies invariance of a product measure under reindexing.

`blockPermutation_refinedPermutation` applies this comparison to the
refinement that moves each coarse block with its subblocks in order. The
permuted flattened shape has the lengths of those subblocks in the new
order. The flattening index formula then identifies the two images of an
arbitrary coordinate by its outer block, inner block and position within
that inner block.
