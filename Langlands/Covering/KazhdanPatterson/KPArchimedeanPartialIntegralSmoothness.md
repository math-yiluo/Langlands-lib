# Smoothness of partial archimedean integrals

`KPArchimedeanPartialIntegralSmoothnessStatement` integrates left translates
of a smooth power-center induced section. The translating arguments have
trivial finite projection, and their spherical weight with exponent
\(l+\rho\) must be integrable for the given measure. The resulting section
is smooth in the archimedean directions.

The enveloping derivatives stay in the same induced space. On a compact set of
evaluation points, the matrix entries and inverse entries are integral outside
a common finite set. Multiplication by a translating argument preserves this
condition, so the star-section spherical bound, applied to the power center,
bounds each derivative there. The compact right-translation inequality
bounds its dependence on the evaluation point by a constant. The given
integrable weight therefore dominates every derivative over the compact set,
and smoothness follows from
`archimedeanSmooth_integral_of_dominated_envelopingDerivatives`.
