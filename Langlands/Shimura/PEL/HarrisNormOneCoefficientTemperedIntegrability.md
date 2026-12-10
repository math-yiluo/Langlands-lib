# Absolute integrability of Harris discrete-series coefficients against tempered characters

`harrisNormOneCoefficientTemperedIntegrability` proves
`HarrisNormOneCoefficientTemperedIntegrabilityStatement`. For a normalized
inverse coefficient \(b\) of a Harris discrete series and a regular tempered
character \(\Theta\) with the same central character, the product
\(b\Theta\) is Haar integrable on the norm-one group.

The proof applies `harrisNormOneCoefficientIntegrabilityStrictReduction`
to `harrisNormOneExcessWeightedWeylDiscriminantIntegrability` and
`harrisNormOneTemperedCharacterGrowth`. The reduction uses strict
discrete-series height decay. With \(H\) the squared Hilbert–Schmidt height
and \(\Delta\) the absolute Weyl discriminant, the coefficient is bounded
by a constant times \(H^{-(n-1+\eta)/2}\) for some \(\eta>0\). The
discriminant-weighted character is bounded by a polynomial in \(1+\log H\).
Absorbing this polynomial into a constant times \(H^{\eta/4}\) gives a
majorant proportional to \(H^{-(n-1+\eta/2)/2}/\sqrt{\Delta}\). The weighted
Weyl integrability theorem applies at the positive excess \(\eta/2\).
Local integrability of the regular character and continuity of the
coefficient supply almost-everywhere strong measurability of the product.
