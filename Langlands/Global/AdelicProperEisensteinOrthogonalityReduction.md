# Reduction of proper Eisenstein orthogonality to norm-one pairing estimates

Module `Langlands.Global.AdelicProperEisensteinOrthogonalityReduction`.
`properEisensteinOrthogonalityReduction` proves `ProperEisensteinOrthogonalityStatement` from the finite parabolic Levi centre transfer, Fréchet meromorphic continuation, and `ProperEisensteinPairingRegularityStatement`. The latter supplies smooth rational representatives for the family on the relative imaginary axis and for the full-group square-integrable test. It requires integrability of the products of their enveloping translates on the norm-one quotient and continuity of the scalar pairing in relative imaginary coordinates.

The proof first transfers the inducing data and the test to a positive matrix embedding, preserving their automorphy and square-integrability. The test is centre-finite and invariant under the ambient positive split centre. The infinitesimal-character argument of `properEisensteinRelativeOrthogonality` gives zero on the norm-one quotient at all relative imaginary parameters.

The relative–ambient parameter equivalence splits an arbitrary imaginary parameter. Continuation covariance expresses the full Eisenstein value as the relative value times the ambient parameter character. That character is trivial on the norm-one subgroup, so both smooth representatives yield the same quotient slice. Conjugation exchanges the order of the two factors and preserves integrability and vanishing.

The full-group test remains invariant on each positive central translate. The Eisenstein representative transforms there by the ambient parameter character, since its relative part is invariant. `topPairingTransport` identifies the compact-times-Levi integral with the norm-one pairing multiplied by a positive Haar scalar and the conjugate character at the translating point. It also transports integrability. This gives absolute convergence and zero on every required slice.

The construction implements the passage from relative parameters to the full square-integrable orthogonality in Patrick Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics **426** (2023), 109107, §4.2, (4.6).
