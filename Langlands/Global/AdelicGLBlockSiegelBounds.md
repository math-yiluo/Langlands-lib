# Logarithmic and height bounds for block Siegel representatives

The function `blockAdjacentLogGap` takes the maximum of zero and the
differences \(x_j-x_{j+1}\) for adjacent positions in the same block.
Every adjacent difference is bounded by the maximum, and a positive
maximum is attained at an adjacent pair.

In the block Siegel chamber with parameter \(t\geq 0\), telescoping bounds
each forward difference \(x_b-x_a\) in the same block by \(rt\), where
\(r\) is the rank. Across a pair \(j,k\) in that block, with
\(a\leq j\) and \(k\leq b\), the two outer forward differences therefore
give
\(\exp(x_b-x_a)\leq \exp(2rt)\exp(-(x_j-x_k))\).
Telescoping backward uses the maximum gap instead. Subtracting the block
average from each coordinate and using a common absolute bound \(B\) for the
block sums gives \(\lVert x\rVert_\infty\leq B+r(t+\operatorname{gap}(x))\).

For positive rank the projected matrix height of `positiveDiagonal` is at
most \(r^{[F:\mathbb Q]}\exp([F:\mathbb Q]\lVert x\rVert_\infty)\).
The positive idele entries and their inverses have archimedean norm at
most \(\exp(\lVert x\rVert_\infty)\) and finite norm one. The existing
diagonal height inequality gives the bound. Continuity and
submultiplicativity give the same exponential rate after multiplying by
compact left and right factors, with a larger constant.
