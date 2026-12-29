# Truncation in the Fourier discriminant estimate

Fix a connected reductive group $G$ over a nonarchimedean local field $F$ of characteristic zero. Write $T_y$ for the stabilizer of a regular semisimple $y$ in $G(F)$, $d(y)$ for `lieDiscriminantFactor F y` and
$$
\ell(y)=\max(1,-\log |\operatorname{lieDiscriminant}(y)|_F).
$$
The absolute value is residue normalized. For [kernel data](Comparison.md) $P$, use $dy=P.\mathrm{dx}$ and the positive Fourier transform of its invariant pairing. Write $J_y$ for the orbital integral with the factor $d(y)$ and the given quotient measure on $T_y\backslash G(F)$. The height $\sigma$ in the group estimates is [the logarithmic matrix height](../../HarmonicAnalysis/HarishChandraSchwartz/RationalWeights.md) for any closed representation of positive dimension. Each polynomial bound below means $cR^n$ with $c\ge 1$ and $n\in\mathbb N$, including zero. Constants and exponents may differ between estimates.

## Four estimates

* `OrbitFourierLocalizationStatement` concerns compact sets $Y,L$ in the Lie algebra. There is a compact $B$ and a polynomial bound such that for every regular $z\in L$ and every neighborhood $V$ of $z$ there are tests $f,h$ with $\operatorname{supp}f\subseteq V$, $\int f=1$ and $\int |h|\le 1$. Every point $v$ of the support of $h$ is regular with $d(v)=d(z)$. For every regular $y\in Y$ one has $J_y(\widehat f)=J_y(\widehat h)$. If $\widehat h(g^{-1}y)\ne 0$, there is $a\in F^\times$ with $g^{-1}y\in aB$ and $\log |a|_F\le c\ell(z)^n$. Here and below $g^{-1}y$ denotes the adjoint action. This estimate uses no coherence of the measures.
* `RegularOrbitHeightStatement` is a quantitative form of [compactness modulo the centralizer](CartanCompactness.md). Near each regular $x$ there is a neighborhood $U$ such that for every compact $B$ there is a polynomial bound with the following property. For regular $y\in U$, $R\ge 1$, $g^{-1}y\in aB$ and $\log |a|_F\le R$, some $t\in T_y$ satisfies $\sigma(tg)\le cR^n$.
* `RegularTorusCutoffStatement` uses [coherent measures](Analysis.md). Near each regular $x$ there is a fixed neighborhood $U$ and a polynomial bound such that for every $R\ge 1$ a single continuous compactly supported complex weight $w$ has $|w|\le cR^n$, vanishes above height $cR^n$ and satisfies
$$
\int_{T_y} w(tg)\,dt=1
$$
  for every regular $y\in U$ and $\sigma(g)\le R$. The left side depends only on the coset $T_yg$.
* `RegularTorusGrowthStatement` uses the same coherence. For $R\ge 1$, every continuous compactly supported complex weight $w$ bounded by $R$ and vanishing above height $R$ satisfies
$$
\left|\int_{T_z}w(tg)\,dt\right|\le cR^n
$$
  with a common polynomial for all such $R,w$, all regular $z$ and all $g\in G(F)$.

## Origin and deduction

These are internal estimates for a direct approach to the [bound on one Fourier density](OrbitDensityReduction.md). The idea is to use a compact truncation when interchanging the orbital and Fourier integrals. This leads to the two different conditions on torus fibres. The input fibre must have integral one where the orbital integral is taken. On the output fibre a polynomial bound suffices. The localization condition is motivated by averaging tests over a compact open subgroup to make the phase integral vanish far out on the orbits. Neither localization nor the three height estimates are claimed as theorems here.

`OrbitDensityBoundReductionStatement` states that [Howe finiteness](../LieTrace/OrbitalHowe.md), [ordinary orbital integral estimates](Orbitals.md) and the four estimates imply `OrbitDensityBoundStatement`. The idea of the implication is as follows.

Fix $x$ and a compact set $L$ of second arguments. Enclose $L$ in a compact open additive subgroup. The Fourier transforms of tests supported there have a common open group of periods. Howe finiteness and local constancy of orbital integrals give a neighborhood of $x$ on which all these Fourier orbital evaluations are constant. Choose a test $b$ of integral one supported there, inside both neighborhoods from the height and cutoff conditions, with $d(y)=d(x)$ on its support.

Apply localization with $Y$ the support of $b$. Take $V$ small enough that the given density $\theta$ is constant there and $V$ lies in the regular locus and the chosen additive subgroup. Then $\theta(z)=J_y(\widehat h)$ throughout $Y$. The orbit height estimate followed by the cutoff puts this last expression in the form
$$
d(x)\int_{G(F)} w(g)\widehat h(g^{-1}y)\,dg
$$
where both the height of the support and the norm of $w$ have polynomial bounds in $\ell(z)$. Integrate against $b(y)$ and transpose the Fourier transform by symmetry and invariance of the pairing. This gives
$$
\theta(z)=d(x)\int h(v)\int_{G(F)}w(g^{-1})\widehat b(g^{-1}v)\,dg\,dv.
$$
Inversion preserves the height and the Haar measure. Integrate first over the fibres of $T_v\backslash G(F)$ and apply the growth estimate. The inner integral in absolute value times $d(v)$ is at most a polynomial in $\ell(z)$ times $J_v(|\widehat b|)$. The ordinary orbital bound controls this last quantity uniformly in regular $v$. Now use $d(v)=d(z)$ on the support of $h$ and $\int |h|\le 1$.
