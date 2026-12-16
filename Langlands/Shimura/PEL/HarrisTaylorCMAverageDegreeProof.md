# Clearing the denominator before specialization

`InitialPolarization.averageDegree` applies
`Rationalization.exists_integral_multiple` to the averaged morphism on
the whole base. If the resulting map represents $n$ times the average,
multiplying this map by the same signed integer $n$ gives a representative
of the positive multiple $n^2$.

The rational identity survives a base change with its dual comparison.
Indeed the comparison acts linearly on the sum of pullbacks, and
`DualWitness.rationalPullback_baseChange` identifies each term by
naturality of the dual abelian scheme. On every algebraically closed
field-valued fibre, the CM average is a rational polarization. If a
polarization represents $m$ times the average, the actual map under
consideration represents $n^2/m$ times that polarization, so it is a
polarization by `DualWitness.isPolarization_of_positive_rational_multiple`.
This argument also gives `polarization_of_average` for positive rational
multipliers. Cancelling the dual comparison and applying the geometric
fibre criterion from `CubicPolarizationLocus.PolarizationCriterion`
proves the isogeny condition over the base.

The target is connected by geometric connectedness and openness over the
connected base. Local constancy of the finite flat rank of the isogeny
makes it constant, and surjectivity makes it positive.
`IsAverageModel.pull` preserves this degree by applying
`HasConstantDegree.of_isPullback` to the Cartesian square and
`HasConstantDegree.post_iso` to the isomorphism of dual presentations.
It therefore preserves both the multiplier and the degree even through
successive changes of base.
