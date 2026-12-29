# Decay of the twisted Jordan average

Let $f$ be continuous and compactly supported on the adèles of $F$ and
satisfy `JordanTranslationBound`. Let $\chi$ be a continuous unitary idèle
character trivial on principal idèles and nontrivial on the norm-one group
$I$. Normalize Haar measure on $I$ so that principal idèles have covolume
one. For sufficiently small $|t|$ the weighted average satisfies

$$
\left| |t|\int_I \chi(u) f(tu)\,du \right|\le C |t|^{1/[F:\mathbb Q]}.
$$

The proof uses the unfolding of `KPRankTwoJordanTwistedAverage` on a
fundamental domain for principal idèles. In the resulting integral of the
weighted theta sum, subtract the additive integral of $f$ multiplied by
$\chi(u)$. Its integral is zero by `jordanTwist_fundamental_integral`.
The error estimate of `KPRankTwoJordanQuantitativeRiemann` holds uniformly
on the domain since multiplication by $u$ preserves the idèle norm.

`jordanMellinDensity` evaluates this weighted average at `splitIdele F s`.
The norm is $e^s$, so the bound gives exponential decay $C e^{s/[F:\mathbb Q]}$
as $s$ tends to negative infinity.
