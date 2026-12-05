# Ordinary regular orbital integrals from a discrete-series coefficient

Kottwitz begins the proof of Lemma 3.1 by using a normalized discrete-series
matrix coefficient to compute the orbital integral of a pseudo-coefficient.
This module isolates that comparison for the norm-one group of the Harris
similitude datum and for the supplied Haar and quotient measures.
[Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*, p. 659](https://doi.org/10.1007/BF02100620)

`HarrisNormOneDiscreteSeriesCoefficientStatement` requires a unit
\(K_\infty\)-finite vector \(x\), a positive real normalization \(d\), and a
regular character \(\Theta_0\) of the chosen discrete series \(P_0\). Its three
premises concern the same function

\[
b(g)=d\langle x,P_0(g^{-1})x\rangle,\qquad g\in G_1 .
\]

- `HarrisNormOneCoefficientCharacterPairing` requires absolute integrability
  of \(b\Theta\) and its unsigned delta pairing against regular representatives
  of the tempered characters with the prescribed inverse central character.
- `HarrisNormOneCoefficientOrbitalDensity` requires each regular orbital
  evaluation on the family of compact test restrictions and the additional
  coefficient \(b\) to lie in the pointwise closure of the complex span of
  their regular tempered character pairings.
- `HarrisNormOneCoefficientOrdinaryOrbitalFormula` requires absolute
  convergence of the orbit integral of \(b\). It specifies its vanishing
  on regular nonelliptic orbits and its value on regular elliptic orbits as
  \(\Theta_0(\gamma_1^{-1})\) divided by the volume of the supplied real
  slice centralizer, where \(\gamma_1\) is the normalization of \(\gamma\).

The proof uses uniqueness of `HasTrace` on each compact test. For a test with
signed delta traces, a generating character pairing takes the value on that
test equal to \(s=(-1)^{n-1}\) times its value on \(b\). This equation defines a
closed linear subspace of the product of the evaluation coordinates.
The density premise places each ordinary orbital evaluation in that same
subspace. The comparison uses scalar integrals of \(b\Theta\) and keeps the
operator trace for the compact tests in the existing `HasTrace` formulation.

The restriction to the multiplier level of \(\gamma\) contributes the
positive split-central factor \(\chi(z)\) to the compact test integral,
where \(\gamma=z\gamma_1\). Quotient induction and scalar linearity of the
integral carry the factor through the orbital integral. Inverse central
covariance gives
\(\Theta_0(\gamma^{-1})=\chi(z)\Theta_0(\gamma_1^{-1})\), so the coefficient
formula yields the required value at the original point. This argument uses
the norm-one normalizations and measures on both multiplier components.

`harrisRegularPseudoCoefficientOrdinaryOrbitalReduction` proves
`HarrisRegularPseudoCoefficientOrdinaryOrbitalReductionStatement`, which is
the implication from the coefficient data to the ordinary orbital formula.
