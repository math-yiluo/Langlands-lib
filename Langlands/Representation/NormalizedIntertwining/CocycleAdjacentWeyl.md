# The Weyl lift of an adjacent block transposition

These are consequences of the signed lifts used in `Basic` for the
intertwining operators of Mœglin and Waldspurger, *Le spectre résiduel de
GL(n)*, §I.1. The inversion set of an adjacent block transposition is
the singleton containing the exchanged pair. On matrix coordinates,
the inversions are all pairs from those two blocks in the original order.

The proof counts the inversions with a fixed first coordinate by identifying
the coordinates of the second block with its finite index type.
`weylRepresentative_adjacent` writes the forward lift as the permutation
matrix times a source Levi block scalar. Its sign is minus one raised to
the size of the second block on the first block, and one elsewhere.

The coordinate permutations for the forward and return swaps are inverse.
Applying the signed permutation matrices in succession therefore yields
a diagonal matrix. On each exchanged block the sign exponent is the size
of the other block, and on every other block it is zero.
`weylRepresentative_adjacent_square` identifies this diagonal matrix with
the corresponding source Levi block scalar.
