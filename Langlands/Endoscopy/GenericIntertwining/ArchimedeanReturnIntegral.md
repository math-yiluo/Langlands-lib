# Opposite continuations and reverse ratios

For compact labels \(i,j\) write \(w=a_j a_i^{-1}\) for the ratio lift.
A pair of opposite continuations uses \(w\) and its inverse, with the
second inducing representation transported along \(w\). A gallery uses
the ratio from \(j\) to \(i\) and the representation at \(j\) transported
directly from the initial label.

`MeromorphicFamily.reindex` transports the lift, representation and base
twist by equalities. `pullSpace` and `pullMeasure` place the return
measure on the domain of the inverse lift. Reindexing preserves both
normalization and the property of representing the integral. `backward`
uses these constructions for the equalities `ratio_inverse`, `ratio_act`
and `ratio_parameter`. `evaluate_backward` identifies the composite on
the second space with the composite in the opposite-continuation
convention by comparing the underlying functions of smooth sections.

`RatioIntegral.normalizes_of_integral` permits independent choices of
continuation of the same integral and of the expression for the scalar.
For the latter the two formulas must agree on a nonempty open set.
The proof uses uniqueness of the unscaled continuation, followed by the
meromorphic identity theorem for the two scaled families.

`RatioIntegral.reversible_of_wall` starts from a `Wall.NormalizedPair`
for a nonzero direction \(H\) and the measures of the two ratios. It
requires the two scalar comparisons with the forward multiplier evaluated
at \(\nu(H)\) and the backward multiplier evaluated at
\(t(w.\mathrm{split}^{-1}H)\), each on a nonempty open set. Apply
`Continuation.normalizedBy_wall` to both continuations, reindex the
second, and compare to the prescribed normalizations. The imaginary
inverse of the pair then gives `Reversible`, the single-crossing input
for `IntegralSystem`. This comparison does not assert existence of a
normalized pair for any specified spectrum.
