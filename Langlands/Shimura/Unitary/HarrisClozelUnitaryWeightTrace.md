# Trace comparison from matching at regular unitary norms

`IsRepresentedTwistedNorm` records that a given norm occurs either at a contributing rational point of the division test on the norm-one group or as the coordinates of a contributing principal point for the unitary test.

`divisionTwistedTrace_eq_half_unitaryTrace_of_unitaryWeights` proves that the twisted trace of the division test is half the trace of the unitary test. The tests are integrable adelic test functions. The division test has a factorization and regular twisted norm support at a finite division place, and the contributing unitary points are regular. Besides the stated measure hypotheses the comparison requires the following data.

* For a regular unitary twisted norm represented on either side, `HasAlgebraChartTwistedData` gives a real sign place and chart data.
* For a regular twisted norm with no rational unitary conjugate, each rational point of its fibre has an obstructed real factor.
* For every regular twisted norm equal to the coordinates of a rational unitary point, the total division fibre weight equals the total contributing unitary Gram-class weight with the transported centralizer measure. This applies also to rational unitary points at which the test does not contribute.

`divisionTwistedTrace_eq_half_unitaryTrace_of_signInvariantWeights` gives the same comparison with the chart hypothesis replaced by `HasRealSignInvariantFibreIntegrals` on the represented regular unitary fibres. The chart version follows by `hasRealSignInvariantFibreIntegrals_of_algebraChart`.

## Origin and proof

This refines the comparison in `HarrisClozelTraceComparison` using `HarrisClozelObstructedFibre`. Expand the two traces geometrically. Reselect the division representatives using `unitaryReselectionSet` with the least ambient unitary coordinates as the preferred subset. The resulting norms meet both dichotomies. Any norm conjugate to a unitary element is itself unitary, and any norm conjugate to a preferred coordinate is itself a preferred coordinate.

`canonicalExpansion_eq_sum_unitaryFibre_half_of_signInvariant` gives the division expansion with `unitaryFibreMeasure`. Apply `geometricSide_eq_half_of_totalWeights`. At a unitary norm the retained measure is the original quotient measure. At a nonunitary norm the omitted weight is zero. For an unmatched division index with unitary norm, choose the rational unitary point with those exact coordinates and apply weight matching. The sign place and absence of a contributing principal unitary conjugate give zero by `unitaryContributingTotalWeight_eq_zero_of_no_contributingPrincipal`.

For an unmatched unitary index, apply weight matching in reverse. A contributing rational point on the division fibre would be represented by a twisted class whose least fibre index has norm conjugate to the given one. Excluding this possibility proves vanishing by `divisionFibreTotalWeight_eq_zero_of_no_contributingPrincipal`.
