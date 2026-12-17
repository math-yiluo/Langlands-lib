# Real gaps for inverted roots of block permutations

For a block shape $B$ of rank $n$, let $w$ send source blocks to their
target positions. `datumInvertedRegular` imposes the standard family's
inverted-root regularity at level $R$ on the determinant parameter of $s$
for the representative `datumBlockNormalizer B F w.symm`.

For each fixed $F,n,R$, `exists_invertedGap` supplies a common real bound
$A$ for every shape and permutation. It suffices that
$\operatorname{Re}(s_i)-\operatorname{Re}(s_j)>A$ whenever $i<j$ and
$w(j)<w(i)$. By `permutationInversions_adjacentSwap`, only the swapped pair
occurs for an adjacent swap, giving `exists_adjacentInvertedGap`.

The proof identifies a positive diagonal root with a pair $r<t$. The
Weyl action permutes both coordinates. If the image root is no longer
positive, their order has reversed. A block permutation preserves order
within each block, so `block_inversion_of_coordinate_inversion` yields
a pair of distinct inverted blocks. Restricting the real parameter to the
diagonal gives the sum of the block determinant characters weighted by
the real parts of $s$. By `diagonalForm_blocks_root` the functional is the
corresponding real gap times a positive `diagonalRootScale`. An upper
bound of $R$ divided by this scale over the finite set of ambient positive
roots works uniformly.
