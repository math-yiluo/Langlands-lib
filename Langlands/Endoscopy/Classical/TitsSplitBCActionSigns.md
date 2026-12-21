# Column coefficients along split Levi blocks

These lemmas derive the signs used in `BC.ActionStatement` directly from
`crossings`, `leading` and `coeff` of `TitsMatrix` and the interval description
`BlockMap.Matches` of `TitsBlocks`. They compare columns in the source basis,
with offsets in the target basis numbered from zero.

Consider two consecutive source axes in a block. Every third axis lies on the
same side of both, and its image lies on the same side of both images since
these are also consecutive. Thus it contributes equally to the two crossing
counts. If the block is unflipped, neither axis contributes to the other.
On a flipped block the first axis counts the second, and the second does
not count the first since their images are in decreasing order. The proofs of
`crossings_straight_step` and `crossings_reversed_step` compare the filtered
sets directly. Induction along the interval gives `crossings_block`. On an
unflipped block the count is constant. On a flipped block the count plus the
source index is constant.

For target offsets $u,v$ in a flipped block, let $i,j$ be the corresponding
source indices in reverse order and let $C$ denote the crossing count. Then
$C(i)+v=C(j)+u$. Hence the coefficients at $i$ and $j$ differ by the factor
$(-1)^u(-1)^v$. The factor in `leading` for a flip depends only on the type.
The reciprocal in the paired column leaves the relative sign unchanged, as
does the common extra sign for a symplectic flip. This proves
`coeff_block_reversed`. In the unflipped case `coeff_block_straight` gives
equality on each side. These are the signs of the pinned antidiagonal in the
inverse transpose and of ordinary transport, respectively.

Suppose the terminal interval of axes is fixed without flips. By injectivity,
earlier axes map to earlier axes. The crossing set of each terminal axis is
therefore exactly the set of all flipped axes (`crossings_fixed_tail`). Each
such column, its paired column and the odd middle column have the same
coefficient $(-1)^{\#\mathrm{flips}}$ (`coeff_fixed_tail`). This scalar
cancels under conjugation on the residual block.
