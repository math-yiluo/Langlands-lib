# Vanishing of constant terms under order-zero decay

Assume `ConstantTermXiEstimateStatement`. Let $G$ have inner type, fix Iwasawa
coordinates $d$ and let $P$ be a parabolic pair with a nonzero vector in
$\mathfrak a\cap{}^0\mathfrak g$. Suppose $f:G\to\mathbb C$ satisfies
`IsEnvelopingCenterFiniteFunction R f`, so it is smooth with finite-dimensional
orbit under the center of the right differential action. Assume that for each
real $r\ge 0$ some $B\ge 0$ satisfies

$$
|f(g)|\le B\,\Xi_d(g)(1+\sigma(g))^{-r}\qquad (g\in{}^0G).
$$

Then for every $m\in{}^0L$, $Y\in\mathfrak a\cap{}^0\mathfrak g$ and every
Borel Haar measure on $N$, the following integral converges absolutely and vanishes.

$$
\int_N f(nm\exp Y)\,dn=0.
$$

This internal variant of Harish-Chandra, *Harmonic analysis on real reductive
groups I*, J. Funct. Anal. 19 (1975), §18, Theorem 1, printed pp. 147–148,
uses the spherical estimate motivated by §10, Lemma 2, pp. 130–131 and §16,
Lemma 1, pp. 144–145. The order of factors agrees with
`ParabolicFamilyConstantTermStatement`. The formulation isolates the case
needed for coefficients where the initial decay bound concerns $f$ alone.
Smoothing in the zero group allows one to obtain estimates for the differential
family of each average without requiring decay along the split center of $G$.
