# Stationary phase at infinity from the chart inputs

`FourierInfinityStationaryPhaseReductionStatement` derives
`FourierInfinityStationaryPhaseStatement` from two hypotheses: the chart acyclicity at
infinity (`InfiniteFourierChartAcyclicityStatement`) and the vanishing-cycles triangle
statement (`VanishingCyclesTriangleStatement`). Only the second clause of the triangle
statement is used, namely the existence of a compatible system of vanishing-cycles maps for
the strict chart at infinity. The theorem `fourierInfinityStationaryPhase_of_chart_inputs`
proves the reduction.

The conclusion concerns a finite field, a prime ℓ invertible in that field, and a nontrivial
additive character with values in \(\overline{\mathbf Q}_{\ell}\). It formalizes the two
assertions of Laumon (1987), Proposition (2.3.3.1), p. 161, using the nearby-cycles exchange
of SGA 7 XIII (2.1.7.1), p. 101.

For any bounded constructible input, chart acyclicity makes the special restriction of the
extended kernel vanish, so the map from nearby to vanishing cycles in the chosen
vanishing-cycles triangle of the strict chart is invertible. The trait restriction at infinity
is invertible (`isIso_infiniteFourierTraitRestrictionMap`). With the proper nearby-cycles
exchange, these identify the target nearby cycles with the direct image of the chart vanishing cycles. On a nonempty
lisse open, the complementary closed points give the stalk product, with the counits as
its projections. Vanishing allows the product to extend to all lisse opens. The functoriality
of the system gives the naturality condition (`infiniteFourierStalkRestriction_naturality`).
Its equivariance, together with the equivariance of the strict target comparison
(`infiniteFourierTargetComparison_equivariant`), gives the arithmetic condition
(`infiniteFourierStalkRestriction_equivariant_of_targetComparison`).

When the Weil realization of the input is perverse, the identity-chart comparison with the
geometric generic restriction gives target stalk cohomology only in degree \(-1\).
Every chart vanishing stalk over the geometric special point is a direct factor of the
product for the empty open. Applying cohomology to the retractions gives the same degree
bound for each such stalk.
