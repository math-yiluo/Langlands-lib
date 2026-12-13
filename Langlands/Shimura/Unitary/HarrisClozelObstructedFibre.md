# Excluding obstructed rational fibres from the twisted geometric expansion

`canonicalExpansion_eq_sum_unitaryFibre_half` gives a formula for the geometric expansion of the canonical average of a factored division test. The representatives have regular twisted norms. On fibres with unitary norm it assumes real sign data at rational points as in `HarrisClozelRationalSignExpansion`. On each other fibre it assumes `HasObstructedRealFactor` at every rational point. Under these hypotheses the sum over the least fibre indices has terms equal to the centralizer volume times half the total fibre weight calculated with `unitaryFibreMeasure`.

`canonicalExpansion_eq_sum_unitaryFibre_half_of_signInvariant` gives the same formula assuming `HasRealSignInvariantFibreIntegrals` on the unitary fibres directly. This hypothesis includes the choice of a real place and equality of orbital integrals under its sign translation.

`unitaryFibreMeasure` retains the given quotient measure on fibres with unitary norm. It assigns zero elsewhere so that these indices contribute zero to the displayed sum. The proof uses the original compatible quotient measures throughout the calculation of orbital terms.

## Origin and proof

This adapts `simpleTraceGeometricExpansion_eq_sum_fibre_half` by partitioning the expansion with `sum_eq_sum_divisionFibreRepresentatives` before treating the two cases. On the unitary fibres `divisionNormOneFibreOrbitalIntegral_signUnit_mul_of_rational` extends sign invariance from rational points, and `exists_sum_fibre_twistedOrbitalTerm_eq_half` gives half the sum over the finite support of the class weights.

For each index on an obstructed fibre, `mem_divisionFibreIndices` supplies a rational point of the fibre in the corresponding twisted class. `twistedOrbitalTerm_eq_of_twistedCentralizer_eq` expresses the term using the orbital integral at that point. The integral vanishes by `divisionNormOneFibreOrbitalIntegral_eq_zero_of_obstructedRealFactor`, so the whole finite sum vanishes. This argument requires neither a sign place of the fixed field nor closedness of the orbits of arbitrary adelic points on an obstructed fibre.
