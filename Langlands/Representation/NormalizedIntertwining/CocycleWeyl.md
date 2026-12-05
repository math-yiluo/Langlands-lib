# Signed Weyl representatives in length-additive products

The standard integral in `NormalizedIntertwining.Basic` uses the Tits lift
of each block permutation. The length-additive composition of standard
integrals in Waldspurger, *La formule de Plancherel pour les groupes
p-adiques*, §IV.1 (12), is formulated for parabolics with a common Levi.
In the block-permutation model, comparison of the integral arguments
requires the chosen representatives to multiply. This module proves
that comparison for the literal matrices in `weylRepresentative`.

The coordinate permutation of a block reordering sends each position
to the same position in the reordered block. This gives
`coordinatePerm_mul`. A pair of matrix indices is reversed exactly when
its block indices are reversed. The proof uses the monotonicity of the
block-index map and the fact that the coordinate permutation preserves
order within each block. Thus the absence of a doubly reversed pair for
a length-additive product of block permutations implies the same
property for the coordinate permutations. The reversed-pair counting
identity in `Group.GL.InversionRoots` now gives
`coordinatePerm_length_additive`.

For length-additive coordinate permutations \(x,y\), the disjoint
inversion decomposition restricts to the pairs with first coordinate
\(i\). The inversions from \(x\) in that fiber have first coordinate
\(y(i)\) before inverse transport by \(y\). Consequently
\(d_i(xy)=d_{y(i)}(x)+d_i(y)\). The matrix-entry proof of
`titsLift_mul_of_length_additive` uses this equality on the unique
potentially nonzero entry in each column. Applying it to the coordinate
permutations gives `weylRepresentative_mul_of_length_additive`.

The inverse coordinate comparison identifies the ambient inversion roots
with the coordinates in inverted blocks. The forward comparison shows
that a Tits exponent is constant on each input block. Conjugation by the
diagonal part of the Tits lift multiplies an entry by the product of its
row and column signs.
