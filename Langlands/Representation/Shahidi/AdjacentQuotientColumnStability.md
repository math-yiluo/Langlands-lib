# Stabilizing the adjacent quotient integral

For a fixed column $X$, `adjacentQuotientColumn` integrates the unfolded adjacent kernel of `AdjacentExchangeUnfolding` on the upper-unipotent quotient of $GL_{m+1}$. The results concern the value of the Lean integral. They do not assert absolute convergence of the inner integral.

The block permutation identity `blockWeyl_conjugate_blockSum` writes the second argument as the permutation times the rank transport of $\operatorname{diag}(g,1)u(X)$. Thus adding a small column amounts to right translation by a small upper unipotent. Given an open subgroup fixing the larger Whittaker function on the right, `isLocallyConstant_adjacentQuotientColumn` follows pointwise under the integral.

For $k$ at principal level $j$, the formula `upper_mul_blockSum` transfers $kX$ to $X$ by replacing $g$ by $gk$ and inserting the transported diagonal on the right. Assume that this diagonal fixes the larger Whittaker function and that $k$ fixes the smaller one. The determinant weight is unchanged because $k$ is integral with integral inverse. Right invariance of the quotient measure then gives `adjacentQuotientColumn_mul`.

For positive $j$, `adjacentQuotientColumn_stable` integrates the result against $\psi(-X_{m+1})$ on any compact open additive subgroup containing `adjacentColumnBox` at level $j$. Continuity gives integrability on that subgroup, and `adjacentColumnIntegral_stable` reduces the integral to the box.
