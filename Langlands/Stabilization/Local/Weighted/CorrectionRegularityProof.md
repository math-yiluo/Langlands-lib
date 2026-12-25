# Proof of the cancellation of the common singularity

`Langlands.Stabilization.Local.Weighted.correctionRegularity` proves
`CorrectionRegularity` from `CorrectionLimitStatement`, the local
constancy statement for Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.5, printed pp. 195–196. Throughout, $F$
is a nonarchimedean local field of characteristic zero, $|\cdot|_F$ its
residue-normalized absolute value, $p$ its residue characteristic, and
$T$ the set of nonzero restricted roots. For a point $t$ of the split
torus write $b_t(\alpha)=|\alpha(t)-\alpha(t)^{-1}|_F$ (`perturbationBase`)
and $m(\delta)$ for `multiplicityBase`.

## The power formula

The absolute value is locally constant at nonzero points, by the
ultrametric inequality (`abs_locally`). In particular $|x|_F=1$ near one.
Since $x^m-1=(x-1)\sum_{i<m}x^i$ and the geometric sum tends to $m\ne0$,
`abs_pow_near_one` gives $|x^m-1|_F=|m|_F\,|x-1|_F$ near one. The
identities

$$
x^n-x^{-n}=(x^{2n}-1)\,x^{-n},\qquad x-x^{-1}=(x^2-1)\,x^{-1}
$$

then give, near one,

$$
|x^n-x^{-n}|_F=|2|_F\,|n|_F\,|x-1|_F=|n|_F\,|x-x^{-1}|_F .
$$

This is `rootBase_pow`. It holds for every $n\ge0$, and the first
assertion of `CorrectionRegularity` is its case $n>0$.

## Nontriviality of the filter off the root walls

The proof constructs a sequence of torus points tending to one off the
walls; it does not use an empty-interior argument.

1. `exists_generic`: for a finite set of nonzero vectors $w\in\mathbb Z^I$
   there is $m\in\mathbb Z^I$ with $\sum_i w_i m_i\ne0$ for all of them.
   Enumerate $I$ by $e$ and put $f_w=\sum_i w_i X^{e(i)}\in\mathbb Z[X]$.
   Each $f_w$ is nonzero, since its coefficient at $X^{e(i)}$ is $w_i$. The
   product of the $f_w$ is then a nonzero polynomial, so it does not vanish
   at some integer $N$ (`Polynomial.zero_of_eval_zero`). Take
   $m_i=N^{e(i)}$. This is applied to the characters $\chi(\alpha)$,
   $\alpha\in T$, which are nonzero by hypothesis.
2. `exists_units_seq`: the natural numbers $u_k=p^{k+1}+1$ tend to one in
   $F$, because $|u_k-1|_F=|p|_F^{k+1}$ and $|p|_F<1$. They are integers
   at least $2$, so in characteristic zero $u_k^2\ne1$ and
   $|u_k-u_k^{-1}|_F\ne0$.
3. `offRootWalls_neBot`: put $t_k=(u_k^{m_i})_{i\in I}$. Then $t_k\to1$
   and $\alpha(t_k)=u_k^{K_\alpha}$ with
   $K_\alpha=\sum_i\chi(\alpha)_i m_i\ne0$ (`eval_powers`). The power formula
   and the invariance of $b$ under $x\mapsto x^{-1}$ (`rootBase_inv`) give
   $|u_k^{K}-u_k^{-K}|_F=|K|_F\,|u_k-u_k^{-1}|_F\ne0$ for large $k$
   (`rootBase_zpow_seq`). Hence $t_k$ tends to one inside `offRootWalls`,
   and the filter at one off the walls is nontrivial.

## Chambers

A chamber $P\in$ `parabolics R a` is the set of roots positive at a
point $h\in\mathfrak a$. For such $h$ a root and its orthogonal
projection to $\mathfrak a$ have the same inner product with $h$
(`inner_restrictedRoot`). So the restricted roots of $P$ are the
$\delta\in T$ with $\langle\delta,h\rangle>0$
(`mem_restrictedRoots_posSet`). The regularity of $h$ is not needed. For
$\delta=n\beta$ with $n>0$ the inner product with $h$ is $n$ times that of
$\beta$ (`inner_nsmul_pos_iff`). By `IndivisibleSystem` the restricted
roots of $P$ are therefore the disjoint union, over the indivisible
$\beta$ with $\langle\beta,h\rangle>0$, of the full sets
`positiveMultiples T β` (`restrictedRoots_posSet_eq`,
`pairwiseDisjoint_positiveMultiples`).

`multiplicityBase_eq` shows $m(n\beta)=|n|_F$ for indivisible $\beta$
and $n\beta\in T$. Any expression $n\beta=n'\alpha$ with $\alpha$
indivisible and $n'>0$ has $\alpha=\beta$, by the uniqueness in
`IndivisibleSystem`. Then $n'=n$, since $\beta\ne0$ in a real vector
space.

`eventually_base_factor`: since $\chi(n\beta)=n\chi(\beta)$, the value
$(n\beta)(t)$ is $\beta(t)^n$ (`eval_nsmul_pow`). As $\beta(t)\to1$ when
$t\to1$ (`tendsto_eval_one`), the power formula gives, near one and for
the finitely many pairs at once,

$$
b_t(n\beta)=|n|_F\,b_t(\beta)=m(n\beta)\,b_t(\beta).
$$

`chamber_eq`: on the filter, $b_t(\beta)\ne0$ for indivisible $\beta$
because $t$ is off the walls, and $m(n\beta)=|n|_F\ne0$. Hence
$\log b_t(n\beta)=\log m(n\beta)+\log b_t(\beta)$. Each chamber product
is the exponential of
$\sum_\delta\Lambda'(d(\delta))\,i\log b(\delta)$ over the restricted
roots of $P$, with $\Lambda'=\tfrac12\Lambda$ (`Complex.exp_sum`). After
the regrouping, the contribution of $\log b_t(\beta)$ is
$\Lambda'\bigl(\sum_{\delta\in\text{positiveMultiples }T\,\beta}d(\delta)\bigr)
\log b_t(\beta)=0$. The two exponents coincide, so the two chamber
products agree for every $\Lambda$.

## Prime coefficients

`famRestrict` evaluates the family only at chambers, the chosen chamber
containing the face (`famRestrict_congr`). Equality on all chambers
therefore gives equality of `famRestrict` at every face. Hence
`GMFamily.dPrime` agrees termwise for every $Q$. `comparisonPrime` is the
`limUnder` of `dPrime` along `primeRegular`, so it agrees as well. This
is an equality of the limit expressions and asserts no convergence.
