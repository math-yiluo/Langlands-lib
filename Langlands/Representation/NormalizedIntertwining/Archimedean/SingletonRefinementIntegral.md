# Refining an archimedean intertwining integral

In the standard integral of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.1, replacing each block by its singleton coordinates sends the block permutation to the permutation of the ambient coordinates. The Tits representative stays the same, and the block entries of the inversion radical are precisely the inversion-root entries of the refined permutation.

The proof uses `isInversionRoot_coordinatePerm_iff` to identify the two coordinate sets. It compares matrix entries on an inverted upper block, outside the inversion pattern, and on the diagonal. Applying this comparison to both shapes gives the equality of radicals. The coordinate bijection preserves the product of a fixed sigma-finite scalar measure, so it preserves absolute convergence and the integral.

The source inversions of a refined adjacent swap are all pairs of coordinates from the two swapped blocks. The proof uses the order of the block indices and the bijection `BlockShape.indexEquiv` to rewrite a product over these inversions as a product over positions of the two blocks.
