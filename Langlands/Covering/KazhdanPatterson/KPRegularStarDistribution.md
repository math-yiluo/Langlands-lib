# Evaluation of the star pullback on a local sheet

Write $p$ for the projection of the twisted extension equipped with its local
split topology, $x^*$ for the corrected star of $x$, and $\Delta$ for the Weyl
factor. Assume $x^n$ is regular semisimple over a characteristic-zero
nonarchimedean local field. Let $A$ be compact clopen containing $x^*$ with
$p$ injective on $A$. Let $\Theta$ have local values $b(t)$ at all $t^n=x^n$
relative to a bi-invariant Haar measure $\mu$ on the linear group.

`KPRegularStarDistributionStatement` gives a neighborhood of $x^n$ such that,
for each compact open $J\subseteq A$ projecting into that neighborhood and
each Schwartz–Bruhat function $f$ equal to `kpStarPullback` of $1_J$ with
coefficient character $\varepsilon$, one has
$$
\Delta(x^n)|n|_F^r\Theta(f)=\mu(p(J))\sum_{t^n=x^n}
\Delta(t)b(t)\varepsilon(x^*/t^*).
$$
Here the quotient denotes `kpTwistedStarLiftRatio`. The measure of $p(J)$
uses the linear group normalization.

`kpRegularStarDistribution` applies `kpRegularPowerDistribution` with the
coefficient $a(z)=\sum_u 1_A(u z^*)\varepsilon(u)$, summing over the roots
of unity. It is locally constant at each root by `kpRegularStarContinuity`.
Projection is continuous and open. Its injectivity on $A$ lets one replace
$1_J(u z^*)$ by $1_{p(J)}(z^n)1_A(u z^*)$. Finally
`inl_mul_kpTwistedStarLiftRatio` identifies the unique translate of $t^*$
in $A$ with $x^*$ by computing the projection of $x^*(t^*)^{-1}$. This
reduces the coefficient at the roots to the stated character value.
