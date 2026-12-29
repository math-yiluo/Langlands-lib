# Reductions of signed sets for twisted Levi subgroups

T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. 148 (2026), §5.3 before Fact 5.3.1 (p. 1263), §5.4
(5.4.1) and Remarks 5.4.1–2 (pp. 1265–1266), Construction 5.4.5
(p. 1267), §5.5 (5.5.1) (p. 1274), Fact 6.1.7 (p. 1280) and §6.5
(p. 1285). The source is `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

`AdmissibleSet.Reduction D E` is a surjection of finite index sets
$\pi:R\to A$ commuting with the action of $\Gamma$ and with negation.
`id` and `comp` are the identity and ordinary composition of these maps.
`pullGauge` takes the inverse image of the positive set. The equation for
negation makes this a gauge even if positivity is not Galois invariant.

For a morphism $f:S\to T$ and cover data $D,E$ with a common field $K$,
`CoverDatum.IsReduction D E f π` is the condition

$$ f_K^*(\bar b)=\sum_{a\in\pi^{-1}(b)}\bar a \qquad (b\in A). $$

Here $f_K^*$ is precomposition with the base change of the actual scheme
map. The index map goes from the data of $S$ to those of $T$, while the
characters pull back from $T$ to $S$. The definition treats the direction
(5.5.1). For the identity torus map it gives (5.4.1). Only the equation
and the signed actions are needed, so the definitions make sense for
commutative group schemes over fields with an arbitrary field extension.
Applications to local covers require tori and a common Galois splitting field.

`fiber` contains the indices themselves, as witnessed by `mem_fiber`. For
$S\to M_{\rm ab}$ in Fact 6.1.7(1) these indices run over the whole Weyl
orbit of a complementary root. For the second reduction in Fact 6.1.7(2)
they run over the distinct orbits above a weight on $Z(M)^\circ$. The
sum counts each index once even when labels coincide. This distinction
allows both failures of injectivity in §6.5. This module defines the
condition and does not assert existence of either geometric reduction.
