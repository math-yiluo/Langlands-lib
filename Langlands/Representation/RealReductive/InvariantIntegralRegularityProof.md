# Regularity of Harish-Chandra’s invariant integral

`Langlands.RealReductive.invariantIntegralRegularity` proves
`InvariantIntegralRegularityStatement` for connected real points. The proof uses
the compact Cartan case and reduction to a Levi subgroup as in Wallach,
*Real Reductive Groups I* (1988), 7.4.6 and 7.4.8–7.4.10, printed pp. 247–250.
The statement uses the ρ-cover and includes the compact support and normalizer
assertions described in [the statement](InvariantIntegralRegularityStatement.md).

The proof supplies the inputs to `invariantIntegralRegularityReduction` as follows.

* For each real reductive group, `regularOrbitalConstantTerm` reduces the
  regular orbital integral to one on a Levi subgroup. The estimate
  `ellipticOrbitalWeight` on each such Levi and `constantTermContinuity` give
  temperedness by `regularOrbitalIntegralTemperedReduction`. Then
  `regularOrbitalWeightIntegrableReduction` gives the integrable weight
  used for absolute convergence on regular orbits.
* `compactCartanInvariantIntegralOfTestEstimate` passes the derivative bounds
  of `compactCartanTestEstimate` from compactly supported tests to Schwartz
  functions. The resulting compact Cartan theorem also gives its smooth family
  version by `parametricCompactCartanInvariantIntegralOfConstant`.
* `constantTermContinuity` controls the constant term of the conjugation
  average. `invariantIntegralLeviReduction` relates the original invariant
  integral to the one on the Levi. The regularity reduction uses the family
  version of the compact Cartan theorem to obtain smoothness and Schwartz
  bounds as the split variable varies.
