# Ordinary cutoff expansion for a joint test

Write $N$ for the determinant-norm-one adelic matrices in degree two, $\Delta$ for their rational subgroup and $j$ for `periodQuotientHomeomorph`. Equip $N$ with the transport of Haar measure from the norm-one group of adelic scheme points, and $\Delta\backslash N$ with `ordinaryPeriodMeasure`, denoted by $\nu$. Let $\alpha$ be Haar measure on the multiplicative positive reals with the Borel structure. The topological and measure assumptions are those used by `kpJointLinearOperator.canonical`.

For an archimedean function $a$ and finite-place functions $f$, assume their full joint test is continuous with compact support. `jointPeriodTest` is this test pulled back to adelic scheme points. `jointPeriodTest_average` identifies its scalar average with

$$
 W=\operatorname{kpJointLinearTest}(\operatorname{kpJointSplitSource}(\alpha,a), f).
$$

In fact the matrix and scheme maps cancel inside the scalar integral and `kpJointFullLinearTest_split` moves the scalar into the archimedean variable. The data can include a word acting on the finite factors.

Let $b$ be `kpTraceLinearSplitScale F 1 α 1`. For a canonical quotient point $x$, `jointPeriod_sum` gives $b$ times the canonical period as the absolutely convergent sum of $W(y^{-1}\gamma y)$ over $\gamma\in\mathrm{GL}_2(F)$ embedded by `kpTraceNormOneEmbedding`, where $y$ is `periodBase` at $x$. This is `canonicalPeriod_split` with the scalar average identified as above and the two Haar factors cancelled. By `ordinaryPeriod_cutoff`, `jointPeriod_cutoff` gives the integral of this normalized period on a canonical set $C$ as the integral of the untwisted kernel diagonal of $W$ over $j^{-1}C$.

## Spectral identity

`ordinaryJointCutoffExpansion` proves `OrdinaryJointCutoffExpansion F α`. The translated canonical height cutoffs $C_R$ are measurable and compact, and the measures of their complements tend to zero. The choice of cutoffs precedes the finite set $V$ and the tests. For each $V$, the fixed Weyl parameters $z_i$ have Hecke-pair support, are Hermitian and have trace bounded in norm by two.

Suppose $B$ is a scalar multiple of the integrated action of $u$ times the adjoint of that of $v$, where both adelic tests are left fixed by the standard compact at infinity and $u$ is left fixed outside $V$. There are summable coefficients $c_i$ and a correction $J$ satisfying `LineAsymptotic atTop id J` simultaneously for all words. For a word $l$, let $T$ be its ordinary operator times $B$. Assume the discrete compression of $T$ is trace class and $T$ equals $d$ times the ordinary joint convolution for the data $a,f$. Then

$$
 \operatorname{ordinaryCutoffTrace}(T,C_R)+J(R,l)+\sum_i\operatorname{word}(l,z_i)c_i
 = d\int_{j^{-1}C_R} K_W(q,q)\,d\nu(q),
$$

where $K_W$ is the kernel with identity twist. Indeed `kpJointLinearOperator.canonical` expresses this convolution as $b$ times the action of `jointPeriodTest`. Apply `ordinaryCutoffExpansion` with scalar $db$, then `jointPeriod_cutoff`. Only the supplied scalar $d$ remains. The argument uses the given factorization and word realization and makes no existence assertion for them.
