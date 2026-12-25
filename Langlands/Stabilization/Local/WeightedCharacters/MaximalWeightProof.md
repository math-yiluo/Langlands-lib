# Proof of the maximal Levi comparison for a weight

`maximalWeightStabilization` proves `MaximalWeightStatement`, following
the comparison of indices on p. 1180 of Mœglin–Waldspurger X.4.1.

## The logarithmic derivative as a sum over the support

Apply `spectralShift` to the elements $x_i$ of the subgroup
$\mathcal G'$ of the elliptic datum $E$, which lie in the L-group of the
Levi by `EndoscopicDatum.le`. This gives
that the full ratio $f$ (`weightRatio F`) is nonzero meromorphic, the
summands $P_q$ preserved by every $\mathrm{Ad}(g_i)$, their finite support
$S\subset Q$ (with $q\in S$ exactly when $P_q\neq 0$), and the equality of
meromorphic germs between $f$ and the product of the ratios $f_q$ over
$S$. Meromorphy of `maximalWeight vol F` follows: $f'$ and $f'/f$ are
meromorphic, and so is their product with the constant $\mathrm{vol}/2$.

For each summand the partial L-function is nonzero as a meromorphic germ
by `HasPartialL.nonzeroMeromorphic`, and `weightRatio_nonzero` gives the
same for $f_q$. Near each point, a single punctured neighbourhood works
for differentiability and nonvanishing of all the $f_q$ by finiteness of
$S$. Since $f$ agrees with $\prod_{q\in S} f_q$ on a punctured
neighbourhood, so do their logarithmic derivatives
(`logDeriv_congr_nhdsNE`), and the logarithmic derivative of the product
is the sum of the logarithmic derivatives (`logDeriv_prod`).
Multiplication by half the common covolume gives the sum of the individual
contributions (the private lemma `weight_sum`).

## Reindexing over the translates

Put $K=\ker p$. Choose representatives for $T/K$ via
`Subgroup.quotientEquivProdOfLE` and identify $T/K$ with $Q$ via $p$
(`QuotientGroup.quotientKerEquivOfSurjective`). This gives a bijection
$T/A\simeq Q\times K/A$ whose first projection is `weightClass`. The
public lemma `weightClass_fibres` states the consequence: for a surjective
homomorphism $p\colon T\to Q$, a subgroup $A\le\ker p$ of finite index
$[K:A]$ in $\ker p$ and a finite $S\subset Q$, the inverse image $U$ of
$S$ under `weightClass` is finite with $|U|=|S|[K:A]$, and
$\sum_{q\in S}\phi(q)=\sum_{t\in U}[K:A]^{-1}\phi(\mathrm{weightClass}(t))$
for every $\phi\colon Q\to\mathbb C$. This supplies the $U$ of the
statement.

By definition, `weightClass` sends the class of $t\in T$ in $T/A$ to
$p(t)$. By hypothesis each
$t$ is $\iota(z')$ with $p(t)$ the class of $z'$; when also
$\iota(z)=t$, injectivity of $\iota$ gives $z=z'$, which is the
compatibility of `weightClass` with the classes in the full fixed centre.

## The coefficients

For each $t\in U$, `leviCoefficient` gives $A\le B_t$ and the value
$[B_t:A]^{-1}$ of `iLevi`. Restriction of both subgroups to $T$ preserves
the relative index (`Subgroup.relIndex_subgroupOf`). Multiplicativity of
indices in $A\le B_t\le K$ gives $[K:A]=[B_t:A][K:B_t]$ (the private lemma
`index_identity`). The left side is nonzero in Lean's index convention, so
the stable index $[K:B_t]$ is also nonzero. Taking reciprocals gives
$\mathrm{iLevi}(D_t,E)\,[K:B_t]^{-1}=[K:A]^{-1}$, which is the coefficient
comparison of the statement.

## The comparison

Write the logarithmic derivative identity as a sum over $S$, rewrite it
as the sum over $U$ with coefficient $[K:A]^{-1}$ by `weightClass_fibres`,
and replace $[K:A]^{-1}$ by $\mathrm{iLevi}(D_t,E)\,[K:B_t]^{-1}$ after
casting the rational equality to $\mathbb C$. Unfolding
`stableMaximalWeight` gives the equality of meromorphic germs in the
statement.
