# Trace comparison with signature tests

`HasMatchingUnitaryWeights` requires equality of the total division fibre weight and the total contributing unitary Gram-class weight for each regular twisted norm equal to the coordinates of a rational unitary point. It quantifies over all regular bi-invariant Haar measures on the division fibre centralizer and compatible orbital quotient measures. The unitary centralizer receives the image of the division measure.

`divisionTwistedTrace_eq_half_unitaryTrace_of_signatureWeights` shows that the twisted division trace is half the unitary trace. It assumes integrable adelic tests, a factored division test with regular twisted norm support at a finite division place, regularity of contributing unitary points and `HasMatchingUnitaryWeights`. The real tests must be associated in compatible charts and satisfy the elliptic identities at the distinguished place. The datum must be quasi-split at nonsplit finite places and have rank at least three or another real embedding besides the distinguished one.

## Origin and proof

The proof applies `divisionTwistedTrace_eq_half_unitaryTrace_of_signInvariantWeights`. Choose the fibre measures by `hasDivisionGeometricMeasures_fibre`. Use `hasDivisionGeometricMeasures_twistedCentralizer` for the individual rational twisted classes and `exists_isCompatible_divisionUnitaryOrbit` for the corresponding unitary orbit measures. The matching hypothesis specializes to these choices.

The distinguished test gives sign invariance on the regular unitary fibres by `hasRealSignInvariantFibreIntegrals_of_signature`. On a regular fibre with no rational unitary conjugate, `hasObstructedRealFactor_of_no_unitary_conj` gives the required obstruction at each rational point using the finite quasi-split hypothesis and the associated real factors.
