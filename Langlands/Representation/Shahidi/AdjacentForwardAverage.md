# The forward integral after column averaging

Let $W$ be a Whittaker function on $GL_{m+2}$ and $W'$ an inverse-character Whittaker function on $GL_{m+1}$. The function `adjacentWhittakerAverage` integrates the right translates of $W$ by the upper column $u(X)$ over `adjacentColumnBox`, against the phase $\psi(-X_{m+1})$. Left equivariance passes through the scalar integral.

The relation `upper_mul_blockSum` moves $u(X)$ across $\operatorname{diag}(g,1)$ as $u(gX)$. Evaluating its character by `TwoBlockJacquet.sum_superdiagonal_upper` gives the pairing of the last row of $g$ with $X$. Under row self-duality, `adjacentColumnBox_fourier` therefore evaluates the restriction of the average as the product of `adjacentWhittakerRestriction` and `equalRankNormalizedLastRowTest` on that row.

`adjacentWhittakerAverage_corankOne` identifies the corank-one integral at $s$ for the averaged function and $W'$ with the equal-rank integral at $s-1/2$ for the restriction, $W'$ and this row test. The defining quotient integrands agree, so absolute convergence is equivalent for any supplied quotient measure. This calculation is at the level of equivariant functions.
