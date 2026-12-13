# Large scalar dilations of compact families of Schwartz tests

This gives the real estimate used in the scalar dilation argument of Weil, *Sur la formule de Siegel dans la théorie des groupes classiques* (1965), §48, Lemma 21 and Proposition 7. We treat general measures of temperate growth on real normed spaces.

For a compact family of Schwartz functions, `uniform_decay` bounds $\|x\|^k|\phi(x)|$ uniformly by $C(1+\|x\|)^{-l}$. Compactness bounds `dilationSeminorm`, a weighted sum of the two seminorms of orders $0$ and $k+l$ with no derivatives, and the polynomial estimate follows from `pow_mul_le_of_le_of_pow_mul_le`.

Choose $l$ from temperate growth of $\mu$. If $\|x\|^k\ge\delta>0$ almost everywhere, `exists_dilation_majorant` bounds $t^k|\phi(tx)|$ for $t\ge1$ by the integrable function $C(1+\|x\|)^{-l}/\delta$. Integrating gives `integral_dilation_bound`. In particular we may take arbitrary $k$ for a measure supported away from zero and $k=0$ without a support restriction.

`integral_dilation_bound_add` treats a sum of two such measures. On the first component assume that $t^k$ times the absolute value of the dilated integral is at most the absolute value of the original integral. Apply the exponent-zero bound to that original integral. For the other component assume separation from the origin and use the estimate with exponent $k$. The triangle inequality gives the uniform bound on the sum.
