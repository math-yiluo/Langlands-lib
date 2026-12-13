# Cancellation of a positive partition series

`positivePartitionCancellation` proves `PositivePartitionCancellationStatement` by applying the geometric cancellation in Wallach, *Real Reductive Groups I*, §8.7.2 (7)–(8), directly to integrals against tests. The proof uses a single direction for all the decay estimates.

For a purely imaginary linear form $\beta$, let $b_f(\beta)=\int f(X)e^{\beta(X)}\,dX$. In `step`, integration by parts gives

$$
b_{f+iD_H f}(\beta)=(1+\operatorname{Im}\beta(H)) b_f(\beta).
$$

The new test is again smooth and compactly supported. Iteration and the integral bound by $\int |f|$ give `decay`, a uniform bound on $(1+\operatorname{Im}\beta(H))^n |b_f(\beta)|$ for nonnegative imaginary part at $H$.

Rescale the direction from the positivity hypothesis so every generator evaluated at $TH$ has imaginary part at least one. For a multiset $m$ in $S$, write $\beta_m=(\sum m)\circ T$. Its imaginary part at $H$ bounds the length of $m$, hence each multiplicity $k_\alpha$. With $n=2|S|$, `summable_parts` obtains

$$
|b_f(\beta_m)|\le C\prod_{\alpha\in S}(1+k_\alpha)^{-2}.
$$

The multiplicities determine the multiset. The product is summable over the full finite product of copies of $\mathbb N$ by `summable_fintype_nat_prod` and the convergent square reciprocal series.

`cancel` proceeds by induction on the generator set. For the empty set only the empty multiset occurs. On adjoining $a$, absorb the old product into a test $g$. Expanding the last factor gives the difference of the terms for $m$ and $a::m$ with test $g$. Both sums converge absolutely. Insertion gives a bijection onto the multisets containing $a$, with inverse erasing one copy. Subtraction leaves exactly the multisets over the old set, so the induction hypothesis gives $\int f$.

Finally `HasSum.tsum_fiberwise` groups multisets by their sum before composition with $T$. On each fibre the integral is constant, and `tsum_const` multiplies it by the natural cardinality of that fibre. This yields precisely the stated partition counts, even when different forms coincide after composition with $T$.
