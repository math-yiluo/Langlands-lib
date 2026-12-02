# Spherical bound for common-Levi weak constant terms

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakXiBound`,
namespace `Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`.

`CommonLeviWeakTermXiBoundStatement` uses the hypotheses of `CommonLeviConstantTermStatement`.
These include a generic cocharacter \(\nu\), a closed matrix realization of \(G\), a special-vertex
compact subgroup \(K\), source compact and Haar compatibility, and Schwartz membership of the
orbit packets. Fix a field unit \(\tau\) whose powers tend to zero, a component \(t\), and an index
\(q\) with the same literal Levi \(M' = \operatorname{levi}(q)\) as \(t\). If \(\chi\) presents
\(q\), the weak constant term is taken along \(P(\chi^{-1})=\overline{P'}\).

A `SemistandardLeviCompactTrace` \(s\) identifies the points of a Levi scheme with \(M'\) and
supplies the compact trace \(K\cap M'\) and an Iwasawa pair on that scheme.
`s.model.literalXi s.isCompact s.iwasawa` transports its spherical function to \(M'\).
For every such \(s\) and every section \(Y\) on \(t\), the proposition asserts the existence of
a real constant \(c\) such that, for every \(\omega\) in the component orbit and every \(x\in M'\),
the complex norm of
\[
  \mu(\omega)\,(E^G_P Y_\omega)^w_{\overline{P'}}(x)
\]
is bounded by \(c\Xi^{M'}(x)\). The density \(\mu(\omega)\) is `GlobalForm.componentDensity`,
the coefficient of \(E^G_P Y_\omega\) is `C.componentCoefficient t Y ω`, and the weak term
is `oppositeWeakConstantTerm (C.presentation q) τ`. Both the field and the representation
carrier retain their independent universes.

In the proof of VI.4.1(ii), equation (6) expands the density-weighted weak term into the
finite Weyl sum from V.1.1 at regular orbit points. V.2.3 gives the regularity of the weighted
summands on the whole orbit. On the common Levi these terms use unitary twists of
square-integrable coefficients. III.1.2 with exponent \(0\) gives the spherical bound for
the coefficients. The bound extends from the norm-one group across finitely many cosets
modulo the split center, using the unitary central characters and central invariance of \(\Xi\).
Bounded scalar functions on the compact orbit and the triangle inequality give the form
above for a fixed section. [Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, printed pp. 263–264, 289, 294–295 and 309–310](https://doi.org/10.1017/S1474748003000082).
