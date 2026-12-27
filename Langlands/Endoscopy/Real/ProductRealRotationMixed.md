# The mixed roots in a block coefficient

For a positive index $i$ and a negative index $j$, `SignBlock.mixedRoot` uses the values $t_i/t_j$ and $(t_jt_i)^{-1}$. Write $D$ for `mixedDenominator`, the product of one minus each of these root values. The monomial $M$ in `mixedShift` contributes one $t_j$ per such pair. By `EllipticCross.pair_identity`, the product of the two root factors and $t_j$ gives the trace at $j$ minus the trace at $i$. Thus `mixedDenominator_mul_shift` proves $DM=\mathrm{cross}(u,t)$, including at singular tuples.

For block sizes $p,q$ and a discriminant input $B$, `mixedFactor` is
\[
 (-1)^{pq}\frac{\Delta_{II}(\mathrm{mixedRoot})}{\Delta_{IV}(B)}M^{-1}.
\]
Here `EllipticDiscriminant.deltaII` uses the inverse complex phases of the root values minus one divided by the imaginary unit, and `deltaIV` uses the square root of the norm. If the mixed trace product is nonzero, `EllipticDiscriminant.ratio` gives $\Delta_{IV}(D\overline D)/\Delta_{II}=i^{2pq}D$. Since $i^{2pq}=(-1)^{pq}$, `mixedFactor_eq_inv_cross` identifies the value at $D\overline D$ with the reciprocal mixed trace product.

For an even ambient degree and nonzero ambient denominator, `blockScalar_mixed` applies this calculation to the assigned signs. It retains the ratio of the marking and reference labels and the shuffle sign of the weight block. The proof uses `block_denominators_ne` for nonvanishing. This is an algebraic expansion of the scalar with the specified phase convention. It does not establish a normalization of geometric transfer.
