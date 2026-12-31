# Recovering Weyl diagonals from finitely many radii

`KPRankTwoWeylClosureStatement` gives a sufficient approximation criterion for `KPWeylLineExpansion` of `KPRankTwoWeylDifferenceStatement`. Let $P_R(i,t)$ be the unweighted diagonal, $v_i(t)$ a family of pairs on unitary lines at every place, and $w$ the selected place. Write $E_R(t)=\exp(2iRt)$ and $\chi(z)={\rm tr}(z)^2/\det(z)-4$.

`KPFiniteWeylApprox` for $z_i(t)=v_i(t)(w)$ requires a fixed real step $s$ and threshold $R_0$. For each finite set of radii above the threshold, for almost every $t$, for every $i$ and every positive tolerance, one can approximate $P_R(i,t)$ simultaneously at those radii by
$$
 R a + b + E_R(t)c - E_{-R}(t)d.
$$
Here $a,b,c,d$ are arbitrary complex numbers subject to $c=d=0$ unless $\chi(z_i(t))=(E_s(t)-E_{-s}(t))^2$. The null set may depend on the finite set of radii. The coefficients may depend also on the tolerance, index and parameter.

Assume `SeriesIntegrable` for $P_R$ at all sufficiently large $R$. Suppose for each mixed word $l$ that
$$
 \frac{1}{m}\sum_i\int \operatorname{word}(l,v_i(t))P_R(i,t)\,dt-F(R,l)\longrightarrow 0.
$$
The complex scalar $m$ permits the normalization used in `lineGram_word`. Division by zero has the usual Lean value zero. Then $F$ has a `KPWeylLineExpansion` at $w$, with one choice of coefficient functions for all words.

The approximation criterion is an internal consequence of the finite dimension of the radius dependence in the Maass–Selberg formula of `KPRankTwoExactLine`. It separates approximation at finitely many fixed cutoffs from the large-radius estimates and does not require bounds on separate approximating coefficients. The existence of approximating profiles for individual spectral kernels is a hypothesis.
