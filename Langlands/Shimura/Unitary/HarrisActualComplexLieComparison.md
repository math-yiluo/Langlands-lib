# Comparison of the two complex Lie charts for the Harris group

`ComplexLieChartComparisonStatement` identifies the complexification
of the chart on the actual real Lie algebra with the direct complex
similitude splitting after `complexLieHom`. The two maps have the same
multiplier differential and first matrix at each real place. The
proof checks this on simple tensors using the similitude tangent
equation and coefficient change on the matrix charts, then uses
additivity.

`complexLieTangentPoint` sends a vector of the complexified real Lie
algebra to the point over the complex dual numbers with that tangent
at the identity. In the split group coordinates its matrices are
the identity plus epsilon times the chart matrices. Its multiplier
is one plus epsilon times the chart multiplier differential. These
formulas follow by applying the group splitting to the tangent point
and substituting the Lie chart comparison.
