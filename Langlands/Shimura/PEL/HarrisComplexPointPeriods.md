# Period classes of complex points through a chart

`cmHarrisPeriodClassEquiv_chart` combines the pointed classes of
`HarrisComplexPointClasses` with the period comparison of
`HarrisComplexPeriodComparison`. Let a complex point of the Harris CM tower at
level `V` factor through a chart arrow `k` and a map `g` to the representing
base, and let the class of `g` on the image component be represented at a
geometric point `a₀` by a datum `(X₀, o)` whose level orbit `o` is that of a
Weil frame `ξ₀`. The datum satisfies the normalized Lie determinant
condition (`PositiveObjectCondition`, the determinant condition of
`HarrisPolarizedWeilClasses` on actions for the positive auxiliary
involution, hypothesis `hx`) and, separately, the numerical condition on the
representative (`NumericalObjectCondition`, hypothesis `hn`); the positivity
data are carried by the polarized action itself. Then, for
every isomorphism `α` of fibre functors from `a₀` to the chart point, the period
comparison of the point is the level coordinate (`periodLevelEquiv`) of the
period class (`framePeriodClass`) of the pullback of `X₀` along the chart
point, with the base change of the transport of `ξ₀` along `α` as Weil frame;
the theorem also returns a proof `hY` that the pulled-back object satisfies
the normalized Lie determinant condition (`PositiveObjectCondition`) at the
complex point, which `framePeriodClass` requires.

This is the formula used to compute the period comparison locally on a chart.
