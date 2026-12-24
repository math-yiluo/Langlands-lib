# Character integrals detect comparison of elliptic tests

Consider the norm-one torus \(T\) of a quadratic extension \(E/F\), the
double cover \(\widetilde T\), and a continuous auxiliary character
\(\rho:E^\times\to\mathbb C^\times\). The comparison on the fiber product
in Kaletha, *Covers of reductive groups and functoriality*, Proposition
4.5.1 and Remark 4.5.2, motivates the comparison of functions and characters
in this elliptic model. The converse for integrated tests below follows
from Fourier uniqueness.

Write \(I_g(\theta)=\int_T g(z)\theta(z)\,dt(z)\) for the integral against a
continuous torus character. The two matching predicates quantify over
every such \(\theta\).

* `GenuineCharacterMatch` equates the integral of the genuine function
  \(\phi\) against `genuineCharacterEquiv` of \(\theta\) with \(I_g(\theta)\).
  The cover measure uses the uniform probability on the sign kernel.
* `AuxiliaryCharacterMatch` equates the integral of the product of \(A\)
  with `auxiliaryDual` of \(\theta\) on \(E^\times/F^\times\) with
  \(I_g(\theta)\). The quotient measure corresponds to \(dt\) under the
  Hilbert map.

Assume the Borel measurable structures, a Haar measure \(dt\), continuous
functions and `CharactersSeparate` on \(T\). Then `genuineCharacterMatch_iff`
identifies the first condition with \(\phi=\mathrm{genuineEquiv}(g)\),
and `auxiliaryCharacterMatch_iff` identifies the second with
\(A=\mathrm{auxiliaryLift}_\rho(g)\). The proof writes each test as a
lift of a continuous torus function and uses `ComparisonIntegral` to
reduce the equality to `eq_of_characterIntegral_eq`.

`integral_characterComparison_iff` compares the cover and the auxiliary
quotient directly. The integrals coincide for every genuine character
and its image under `characterComparison` exactly when
\(A=\mathrm{auxiliaryComparison}_\rho(\phi)\). For the converse, write
\(\phi\) as the lift of \(g\) and apply the auxiliary criterion above.

`charactersSeparate_nonarchimedeanTorus` supplies the separation hypothesis
over a totally disconnected proper nontrivially normed field. The two
coordinates of the quadratic algebra detect connected subsets of the torus,
so `charactersSeparate_of_totallyDisconnected` applies. The corresponding
real result is `charactersSeparate_realTorus` in `CharacterSeparation`.
