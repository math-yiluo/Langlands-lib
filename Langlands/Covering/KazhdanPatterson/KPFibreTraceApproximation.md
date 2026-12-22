# Pointwise approximation in labelled trace identities

For weights $w_x$ on a fibre $X$, labels $\delta_x$, and a linear term $a$
at label $t$, consider for each $s$ the identity

$$
\sum_{\delta_x=s} w_x z_x = \mathbf{1}_{t=s} a y.
$$

`KPFibreTraceApproximation` requires $(1,1)$ to be in the closure of the
pairs $(z,y)$ giving this identity with convergence in the sense of `HasSum`.
The topology on the multipliers $z$ is that of pointwise convergence. Thus
one only needs to approximate one on any prescribed finite subset of $X$
and on the linear term. If all $w_x$ are nonnegative integers, the terms on
the left in the approximations must also have nonnegative real parts. Pairs
can be chosen separately for different $s$.

This is a criterion for removing the factors at infinity in character
comparisons. It is derived from positivity of the compact open projectors
and the following closedness argument.

* `sum_le` bounds each finite partial sum at label $s$ for integral weights.
  Apply the real part to the convergent identity. A partial sum of terms of
  nonnegative real part is bounded by the real part of the linear term.
  This inequality depends continuously on finitely many coordinates and
  holds also at the pair of units.
* `integral_support` applies this bound to a singleton to rule out nonzero
  weights away from $t$. Any finite set of nonzero terms there contributes
  at least its cardinality at $t$. The bound by $\operatorname{Re}(a)$ forces
  the support to be finite.
* `hasSum_of_dominated` treats other weights whose support lies in that of
  an integral family with its own approximations at the same labels.
  On this finite support the original equality is closed, so it holds at
  the pair of units. This avoids any uniform convergence assumption on the
  approximating series.

For products of admissible characters with specified central action,
`integral_product` applies `exists_kpIntegralTraceTest` at each place and
projects each resulting test to the anti-genuine component.
`distribution_antiGenuineProjection` preserves all the selected character
values. The new product is nonnegative integral everywhere and nonzero
wherever the original product was nonzero. `product_hasSum` therefore
deduces finite support and the exact unlabelled sum for every anti-genuine
test if the pointwise approximation condition holds throughout that family
of tests. No identity of archimedean representations is assumed in the
criterion.
