# Expansion over finite sets of local corrections

`Langlands.Global.IdealCount.eulerIdealProfile` proves
`EulerIdealProfileStatement`. It uses the finite-subset expansion
`tprod_one_add` and the summability estimate
`summable_finsetProd_of_summable_nonneg` from Mathlib.

## A signed product of series

Suppose $f_v$ is a summable real family on $A_v$ for each $v$, with
$\sum_v\sum_a |f_v(a)|<\infty$. The index of the expanded series is
$z=(S,a)$ with $S$ a finite set of indices and $a\in\prod_{v\in S} A_v$.
For fixed $S$, `hasSum_pi_mul` shows that the sum of $\prod_{v\in S}f_v(a_v)$ equals the product of
the separate sums. The proof uses induction on the finite index type,
splitting off one coordinate and applying the product theorem for two
absolutely convergent series. Reindexing along equivalences allows the
sets $A_v$ to vary with $v$.

Applying the finite identity to absolute values gives the sum of norms
at $S$ as $\prod_{v\in S}\sum_a|f_v(a)|$. These products are summable
over finite subsets. The nonnegative series criterion for a dependent sum
therefore gives absolute summability over $z$. Summing first at each $S$
and using `tprod_one_add` gives $\prod_v(1+\sum_a f_v(a))$.

## The two evaluations

Take $c_z=\prod_{v\in S} d_{v a_v}$ and $I_{z,i}=\prod_{v\in S}J_{v a_v,i}$,
viewing these nonzero integral ideals as invertible fractional ideals.
Apply the series calculation to $f_v(a)=d_{va}m(J_{va})$. Multiplicativity
of absolute norm and interchange of two finite products identify the term
at $z$ with the claimed mass summand.

For an integral rational tuple $t$, write $y_i$ for its integral coordinates
and put $C=\prod_i N((y_i))$, the product of the absolute norms of the
principal ideals. Each coordinate is nonzero. If $t$ belongs to a box $J$,
then $(y_i)\subseteq J_i$, so $N J_i$ divides the positive integer
$N((y_i))$. Consequently $1\le C m(J)$ on such boxes. The bound
$$
|d_{va}\mathbf 1_{J_{va}}(t)|\le C |d_{va}| m(J_{va})
$$
gives the absolute convergence needed to apply the series calculation at
$t$. In each coordinate the selected ideals are pairwise coprime, so their
product is their intersection. The product of indicators thus tests exactly
membership in $I_z$, also for $S$ empty because $t$ is integral. If $t$ is
nonintegral then every indicator for $I_z$ vanishes, as required.
