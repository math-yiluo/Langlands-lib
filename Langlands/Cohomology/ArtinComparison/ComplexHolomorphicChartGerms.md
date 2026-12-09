# Holomorphic germs in regular complex charts

`complexPointChart` sends the source of a regular `PointChart` to its open
coordinate target in `ℂ^d`. It transports the chart from identity-test points
to the point space underlying `complexHolomorphicSheaf` along
`rationalSchemePointHomeomorph`.

On the source of this chart,
`isComplexAnalyticAt_iff_of_complexPointChart` identifies the scalar germ
predicate `IsComplexAnalyticAt` with Mathlib's `AnalyticAt` in the
coordinates. The assumption is the existence of the given regular chart at
the point. The comparison uses the Library's definitions of regular charts
and of analytic scalar functions as analytic expressions in local regular
values.

For the forward implication, the inverse chart pulls a global section of
the affine chart to an analytic function by
`RegularChart.contDiffOn_inverse_evaluation`. A local section can be
restricted near the point to a basic open and represented there by a global
section divided by a power of its defining function. The denominator is
nonzero at the point, so these local regular values are analytic in the
coordinates too. Analyticity of the expression defining the germ follows
by composition with the finite tuple of values.

For the reverse implication, each chart coordinate on the source is a ratio
of two regular values on the affine chart. The denominators are nonzero at
the point. Thus the finite tuple of ratios and any analytic function of it
are analytic in the tuple of numerator and denominator values. The inverse
identities of `complexPointChart` give the equality of germs on the chart
source.
