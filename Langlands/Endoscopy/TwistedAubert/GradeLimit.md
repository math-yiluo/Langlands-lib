# The fixed grade and the limit of the standard integral

Assume a `RowIntegralChart` for the support step and the inversion coordinate
measure. Its `transfer` takes a vector of the column representation to the
induced piece by the chart at parameter zero, the compact model `fixedMap` of
the intertwiner, and the inverse sorted chart. `valueAtOne` evaluates the result
at the identity, giving a vector in the underlying Levi grade.

`projected` multiplies the support class by the measure factor of the chart.
Thus `projected_test` computes a scalar test on this vector as the coordinate
integral of the corresponding test on the original section.

For `common_level` take the intersection of the compact open row Levi with
the inverse image of the original section's `rightStabilizer` under the Levi
embedding. Testing a translate of any projected truncation by this subgroup
amounts to translating the point of evaluation in `projected_test` on the
right. By `flat_invariant` the integrand is unchanged. Separation implies that
every projected truncation is fixed by this one subgroup. `grade_admissible`
makes its fixed space finite dimensional. Adjoining the span of one further
vector permits including a prescribed limit in the same finite-dimensional
space.

`test_limits` combines `plain_integral`, `tendsto_flat` and the chart's
`at_compact` formula. The projected vectors converge against all tests to
`valueAtOne` multiplied by the same Tits correction for every original vector.
Finally `valueAtOne_fixed` assumes simultaneous flat truncations of a vector
and its transform in a fixed support step. The projected sequences are related
term by term by `supportVector_fixed`. The finite-dimensional argument
`map_of_test_limits` passes this relation to the two limits. Cancelling the
common unit yields the identity on evaluations at one.
