# Compact Casimir transfer for the Cartan wave

Suppose a bounded operator on Haar \(L^2\) commutes with right translations
by the maximal compact subgroup. In a pairing of two smooth tests with
this operator between them, the compact Casimir can act on either test.
The proof differentiates the translation identity. A compact set contains
the supports of all the translated derivatives, so the restriction of an
\(L^2\) vector to that set gives an integrable majorant after multiplication
by a constant. Each derivative changes sign when moved between the tests.
Applying this twice and summing gives the compact Casimir identity.

For the wave with shift \(1-2\lambda\), the acceleration operator on a
probe is \(\Omega + 2(C_K-\lambda)\) by `CasimirSquareDecomposition` and
`CompactCasimirTestCovariance`. The wave commutes with compact translations,
so when the initial test has compact Casimir eigenvalue \(\lambda\), the
second term pairs to zero. A full Casimir eigenfunction equation on the
propagated tube thus suffices for the weak equation in `CartanWaveScalarPairing`.
The resulting average acts in this pairing by the transform at the full
Casimir eigenvalue.
