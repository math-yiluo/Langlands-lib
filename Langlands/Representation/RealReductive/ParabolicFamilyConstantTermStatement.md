# Constant terms of centrally finite differential families

`RealReductiveGroup.RapidXiDecay d f` means that for every real $r\ge 0$ a
constant $B\ge 0$ exists such that

$$
|f(g)|\le B\,\Xi_d(g)(1+\sigma(g))^{-r}\qquad(g\in {}^0G).
$$

`ParabolicPair.nilradicalTranslate m Y n` denotes $nm\exp Y\in {}^0G$ for
$n\in N$, $m\in{}^0L$ and $Y\in\mathfrak a\cap{}^0\mathfrak g$.

`ParabolicPair.ParabolicFamilyConstantTermStatement` assumes
`ConstantTermXiEstimateStatement` and a group of inner type. Fix Iwasawa
coordinates $d$, a parabolic pair with a nonzero vector in
$\mathfrak a\cap{}^0\mathfrak g$, and any Borel Haar measure on $N$. Let $F$
be a complex-linear family of continuous functions on ${}^0G$ indexed by the
complex enveloping algebra $U$. Each $F_b$ must satisfy `RapidXiDecay d` and
$F_{zb}=0$ for every $b\in U$ and $z$ in a fixed cofinite ideal of the center.
For each $X\in {}^0\mathfrak g$ require

$$
\frac{d}{dt}F_b(g\exp(tX))=F_{\iota(X)b}(g\exp(tX)),
$$

where $\iota$ includes complexification. Then $n\mapsto F_b(nm\exp Y)$ is
integrable with integral zero for every $b,m,Y$ above.

This is an internal family version of the argument in Harish-Chandra,
*Harmonic analysis on real reductive groups I*, J. Funct. Anal. 19 (1975),
§16, Lemma 1, printed pp. 144–145 and §18, Theorem 1, pp. 147–148.
The weight estimate used there is §10, Lemma 2, pp. 130–131. Here the order
of integration is $nma$ and the normalization is $e^{-\rho(Y)}$, as in
`ConstantTermXiEstimateStatement`. The real directions in the derivative
hypothesis suffice for differentiating under the integral and using right
invariance of Haar measure on $N$. Vanishing on a split line then reduces
to `ParabolicDifferentialVanishingStatement`. All estimates are required on
${}^0G$ only, and the conclusion gives the integral before normalization.
