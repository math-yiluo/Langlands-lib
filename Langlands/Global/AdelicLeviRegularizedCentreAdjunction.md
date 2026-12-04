# The common sampled value of the two regularized Levi pairings

The module `Langlands.Global.AdelicLeviRegularizedCentreAdjunction` proves the
adjunction for one standard Levi, assuming a closed matrix embedding of positive size.
It also defines `HasLeviSplitCovariance S f χ`: \(f(\iota(a)g) = a^{\chi} f(g)\) for
every \(a\) in the canonical split centre of the standard Levi \(M_S\) and every
\(g\), where \(\iota : M_S \to G\) is the standard Levi inclusion.

## Statement

`exists_regularizedLeviCentreAdjoint`. Let \(G\) be connected reductive over a number
field with a maximal split torus and a generic cocharacter. Let \(P\) be a set of simple
roots and \(K\) a maximal compact subgroup of \(G(\mathbb A)\) in Iwasawa position for
every standard parabolic and compatible with positive torus coordinates (`hKstd`,
`hKpos`). Let \(\rho\) be a closed matrix embedding of positive size. Then there is a
threshold \(c\) with the following property. Let \(T\) be a truncation parameter with
\(\alpha(T) > c\) for every simple root \(\alpha\), \(\mu_M\) a Haar measure on
\(M_P(\mathbb A)\), \(e\) real-linear coordinates for \(X_F(P_P)\otimes\mathbb R\), and
\(\beta\) continuous with compact support. Let \(x, x'\) satisfy
\(x + \overline{x'} = 0\), and let \(\varphi,\psi\) be automorphic for \(Q_P\) with
`HasLeviSplitCovariance` for \(x\) and \(x'\). Let \(z\) be in the centre of the
enveloping algebra of \(M_P(F_\infty)\). Let \(\varphi'\) be the left increment of
\(\varphi\) by \(z\), and \(\psi'\) that of \(\psi\) by `adelicCenterAdjoint z`. Suppose
that, for every \(R \subseteq P\), the constant terms of \(\varphi\) and \(\psi\) along
\(R\) are finite sums of polynomial orbits with exponents \(\lambda_{R,j}\) and
\(\lambda'_{R,j'}\) of a common degree bound. Suppose also that these exponents pass the
normalized edge test `HasRegularRelativePairLabels`. If \(v\) and \(v'\) are regularized
values at \(\omega = 0\) of the weighted Levi pairings of \((\varphi',\psi)\) and
\((\varphi,\psi')\) (`HasRegularizedLeviTruncatedInnerProduct`), then \(v = v'\).

## Proof

The threshold is the maximum of the thresholds of four results:
`relativeTruncationGammaTermIntegrable`,
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay`,
`exists_relativeLeviLinearPairingAverage_zeroCoefficient` and
`exists_relativeLeviLinearPairing_sampledAdjoint`.

The derived forms \(\varphi'\) and \(\psi'\) are again automorphic
(`IsAutomorphicFunctionOn.leviCentreLeftAction`). They keep the split covariance, because
the centre commutes with the split centre. By `exists_constantTerm_leviCentre_decomposition`,
their constant terms keep the same labels and degree bound. The zero-coefficient theorem
then writes each compact-averaged one-factor pairing at \(T + X\) as a constant \(C(0)\)
plus a polynomial exponential in \(X\) with no zero exponent. This holds for the pairs
\((\varphi',\psi)\) and \((\varphi,\psi')\), and the translation differences have the same
form (`exists_relativeLeviFullRightTranslatedLinearPairing_difference`).

`PolyExpLimit.exists_polynomialExponential_samples_in_chart` chooses finitely many
points \(X_j\) in the regular region and weights \(w_j\) of sum \(1\). These weights
annihilate every polynomial exponential with these exponents and degree. The sampled
adjunction on Levi slices (`exists_relativeLeviLinearPairing_sampledAdjoint`) gives
equal weighted sums at every compact point. Integrating over \(K\) gives
\(C_L(0) = C_R(0)\). Finally,
`exists_hasRegularizedLeviPairing_of_normOneContinuation` realizes each continued value
as a regularized value of the weighted Levi pairing, with a common scalar.
`regularizedLeviTruncatedInnerProduct_eq` identifies \(v\) and \(v'\) with those
values.
