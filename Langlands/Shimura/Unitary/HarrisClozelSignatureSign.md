# Sign invariance from one signature factor

`HasEllipticSignatureFactor` means that the factorization set contains the complex place determined by the real embedding and the local test satisfies `HasEllipticTwistedOrbitalIntegrals` in its signature chart. The real embedding may be the distinguished one.

`hasRealSignInvariantFibreIntegrals_of_signature` assumes a regular unitary twisted norm and either rank at least three or a real embedding distinct from the distinguished one. The orbital integral of the canonical norm-one test on this fibre is invariant under sign translation at some real place of the fixed field.

## Origin and proof

The proof uses the two cases in the elliptic identities. For an elliptic norm, a root on the unit circle gives the algebra chart data by `hasAlgebraChartTwistedData_of_unitCircleRoot`. Then `hasRealSignInvariantFibreIntegrals_of_algebraChart` gives the conclusion.

For a nonelliptic norm, `twistedNorm_realFactorChart_of_fibre` gives the same regular nonelliptic norm at every point of the adelic fibre in that chart. The local vanishing identity gives `hasVanishingRealFactor_of_not_elliptic`. The local representatives from `nonempty_placeFibreRepresentatives` give closed orbits by `isClosed_divisionTwistedOrbit_of_fibre`. Thus `divisionNormOneFibreOrbitalIntegral_eq_zero_of_vanishingRealFactor` makes both integrals zero, including at the sign translate. The real place required for that translation comes from `exists_regularNormFixedField_realPlace_of_unitary` and may lie over another real embedding.
