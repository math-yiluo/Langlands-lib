# Standard coordinates in the merged Levi for an adjacent swap

The adjacent two-block integral in Mœglin and Waldspurger, §I.1, uses
the standard coordinates of the exchanged blocks. The corresponding
factor of the merged Levi has rank equal to the sum of their sizes.
`adjacentMergedEmbedding` identifies its coordinates with the original
ones. The proofs use `BlockShape.adjacent_index` and
`BlockShape.adjacentSwap_index` to pass through the two refinements.
In each order, the first block starts at zero and the second starts
at the size of the first.

`adjacentMergedBlockEquiv_inversionLeviPoint` identifies the merged
factor with the signed two-block Weyl inverse followed by Shahidi's
rectangular unipotent (1984, equation (0.1), p. 72), in the chosen coordinates.
The inverse coordinate permutation preserves positions within each
exchanged block, and the row sign is inherited from the source block.
The radical comparison uses its four block entries. The projection is
multiplicative, so the two comparisons give the formula for the
product.

`adjacentInversionLeviPoint_apply_of_ne` gives the identity at every
other factor. Its one-block refinement uses the same standard
coordinates in both orders. The inverse coordinate permutation fixes
those coordinates and the diagonal sign and radical entries give the
identity.
