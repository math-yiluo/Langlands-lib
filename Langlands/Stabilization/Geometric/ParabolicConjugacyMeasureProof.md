# Invariance and null sets of parabolically induced measures

`parabolicConjugacyMeasure` proves `ParabolicConjugacyMeasureStatement`.
Let $\rho$ be the image of $(\nu\times du)\times dk$ under
$((m,u),k)\mapsto k^{-1}muk$.

## Compact sets and integration

Write $\pi:P\to M$ for the Levi projection. The homeomorphism $M\times U\to P$
followed by the inclusion in $G$ is a closed embedding. For a compact set
$C$ in $G$, the elements $k c k^{-1}$ with $c\in C$ and $k\in K$ form a
compact set. The preimage of $C$ under `parabolicOrbitMap` lies in the product
of the preimage of this latter set under the closed embedding with $K$.
The product measure is finite on this compact product, so $\rho(C)$ is
finite. To integrate a nonnegative measurable function, pull it back by
the orbit map and apply Tonelli with $K$ outermost, then $M$ and $U$.
For an integrable complex function the pullback is integrable for the
product measure. Two applications of Fubini, first separating $K$ and
then separating $U$, give the stated order with $M$ outermost and $K$
innermost. Both formulas retain the given normalization of $dk$.

## The modular factor and conjugation invariance

For $p\in P$ and $m\in M$ set $m'=\pi(p)^{-1}m\pi(p)$. The element
$v=(m')^{-1}p^{-1}mp$ belongs to $U$ by the projection criterion. Thus

$$
 p^{-1}mup=m'v(p^{-1}up).
$$

`radical_change` pulls the inverse conjugation through radical Haar measure
using the Haar character of conjugation by $p$. The factor $v$ disappears
by left invariance. The semidirect product formula for modular characters
identifies the scalar as $\Delta_P(p)$ because both factors are unimodular.

For a nonnegative measurable function $f$ let

$$
 \varphi(a)=\int_M\int_U f(a^{-1}mua)\,du\,d\nu(m).
$$

The change of variables just proved and conjugation invariance of $\nu$
give $\varphi(pa)=\Delta_P(p)\varphi(a)$. Since $G=PK$ and the ambient
Haar measure is right invariant,
`CompactFactorization.lintegral_compact_mul_right_of_modular_hom` shows that
integrating $\varphi(kg)$ against $dk$ is independent of $g$. This is the
claimed conjugation invariance, since the two compact integrals at $g$
and $1$ are the integrals of $a\mapsto f(g^{-1}ag)$ and $f$ against
$\rho$. Equality for all nonnegative measurable $f$ implies equality
of the measures.

## Reduction to a single radical translate

For an invariant measurable set $S$, write $H(m)$ for the assertion that
$mu\in S$ for $du$-almost every $u$. In `ae_fibre`, apply `radical_change`
to the indicator of $S^c$, with $p$ in the Levi. The indicator is invariant
and the factor is finite and strictly positive, so vanishing of the
integral is unchanged. This proves $H(x)\leftrightarrow H(m)$ whenever
$m$ is conjugate to $x$ in $M$.

Pulling back the full-measure condition for $S$ under the orbit map
removes the compact variable, since $k^{-1}muk\in S$ exactly when $mu\in S$
and $dk$ is nonzero. Almost-everywhere Fubini leaves $H(m)$ for
$\nu$-almost every $m$. If $\nu$ is nonzero and carried by the class of
$x$, one can choose such an $m$ in the class and deduce $H(x)$. Conversely,
$H(x)$ implies $H(m)$ throughout the class, hence almost everywhere.
