# Ramified cancellation for each twist

This derives a twistwise version of the cancellation in Waldspurger W4
§5.4, p. 155. For `PinnedComparisonData` and an `IntegralFamily`,
`contribution` sums the original transfer terms of a twist multiplied
by the component indices. `sum_coefficient` first clears the indices
by `ClassDescent.component`, then applies the integral expansion and the
bijection from refined classes to common representatives. `sum_matched`
extracts the matched multiplier of the twist from this sum.

Assume a shifted presentation, an integral adjoint square and the
compact unit normalization of the original stabilizers on one twist.
`Transformation` records how a single permutation transforms the Lie
factor and the original coefficients of *every* twist while preserving
the weighted integral summed over faces. `transforms` constructs it
for each integral element of the pinned adjoint torus. The orbit
identification of `ShiftedMatch.permutes` gives a rational correction
of the action from the adjoint square. `IntegralFamily.total_eq` then
transports the integral with the specified quotient measures.

For an induced torus and nontrivial inertia on the shifted barred
pinning, `ramified` uses `InducedTorus.detects` to obtain an element
with character value different from one and the transformation law on
the entire Lie algebra. Its permutation has no fixed point because the
Lie factors at the representatives are nonzero. Reindexing the group
coefficient sum now multiplies it by this same value, so `twist_zero`
gives vanishing separately for each twist. This deduction requires no
absolute evaluation of the matched multiplier. It is conditional on
the indicated geometric, transfer and measure data.
