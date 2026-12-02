# Domination from the spherical and opposite Iwasawa estimates

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakDominationReduction`,
namespace `Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`.

`commonLeviWeakTermDomination_of_xiBound` derives `CommonLeviWeakTermDominationStatement`
from `CommonLeviWeakTermXiBoundStatement`, `OppositeIwasawaLeviWeightIntegrabilityStatement`,
and the following consequence of Waldspurger's Lemma II.3.4. For the chosen opposite Iwasawa
Levi coordinate \(z(u)\) and modulus \(\delta(u)\) on \(U'=\operatorname{radical}(q)\), some
constants \(A,B\in\mathbb R\) with \(B>0\) satisfy
\[
  B\,\sigma(z(u))\le A-\log\delta(u).
\]
Here \(\sigma\) is the ambient matrix height. II.3.4 bounds \(A-\log\delta(u)\) from below by
a positive multiple of \(1+\sigma(u)\), and bounds \(1+\sigma(z(u))\) from above by another
multiple of \(1+\sigma(u)\). These inequalities give the comparison above. The weight
integrability premise is the left-translated, semistandard form of II.4.3.
[Waldspurger, printed pp. 256–257 and 261–263](https://doi.org/10.1017/S1474748003000082).

The proof takes the compact trace from `semistandardLeviCompactTrace` and uses its
`literalXi` as the nonnegative weight in the domination statement. Positivity is
`rationalXi_pos`, and the spherical bound gives the clause for every section.

To establish measurability on \(U'\), the proof first works on \(G(F)\). If \(g^{-1}y\in K\)
and \(p(g),p(y)\) are the chosen opposite parabolic factors, then \(p(g)^{-1}p(y)\) is
in the intersection of the opposite parabolic with \(K\). Special-vertex compact
splitting puts its Levi projection in \(K\cap M'\). Multiplicativity of the projection
therefore relates \(z(y)\) and \(z(g)\) by a right factor in this trace. The right
compact invariance of `rationalXi` makes \(g\mapsto \Xi^{M'}(m z(g))\) locally constant.
`isLocallyConstant_iwasawaModulus` gives the same property for \(\delta\). Consequently
\(\delta^{1/2+\varepsilon}\Xi^{M'}(m z)\) restricts to a measurable real function on \(U'\).

For fixed \(m\), `rationalHeight_mul_le` bounds \(\sigma(m z(u))\) by
\(\sigma(m)+\sigma(z(u))\). The logarithmic comparison then gives
\[
  \delta(u)^\varepsilon \le
    \exp\big(\varepsilon(A+B\sigma(m))\big)\exp\big(-\varepsilon B\sigma(m z(u))\big).
\]
For \(\varepsilon>0\), `exists_exp_neg_le_rpow` bounds the right side by
\(D(1+\sigma(m z(u)))^{-e}\) for the exponent \(e\) of the integrable majorant.
In the chosen factorization, `dynamicHalfModulus_oppositeIwasawa` identifies the norm of the
half modulus with \(\delta(u)^{1/2}\). Multiplying the two bounds leaves an integrable
majorant \(D w(u)\) for the regularized weight, and `Integrable.mono'` gives its integrability
for `subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)`.
