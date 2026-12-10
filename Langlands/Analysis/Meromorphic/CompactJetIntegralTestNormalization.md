# Compact jet integral normalization by scalar tests

`HasCompactJetIntegralTestNormalization` asks for a holomorphic family of
continuous linear operators from compact test jets into a complex Banach space
`F`. On an input jet for which each specified scalar test of the normalized
integral admits a holomorphic continuation, the operator agrees with the
normalized integral throughout the convergence set. The family of operators
is defined on the full jet space.

`HasCompactJetIntegralContinuation.normalize_of_separating_tests` derives this
property from a continuation after clearing a nonzero constant times a
polynomial with distinct linear factors. The parameter domain is open and
preconnected and contains every root. The convergence set lies inside the
domain, contains a neighborhood of a point in it, and avoids the roots. The
normalizing multiplier is holomorphic on the domain.

The proof applies `exists_differentiableOn_prod_sub_smul_apply` from
`CompactJetIntegralNormalization` to the product of the cleared operator and
the normalizing multiplier divided by the nonzero constant. On the
convergence set, evaluation of this numerator on an input jet equals the
normalized integral times the clearing polynomial. For each scalar test,
the identity theorem carries the tested numerator's equality with the
polynomial times the scalar continuation to every root. The tests separate
points of `F`, so the numerator evaluated on the jet vanishes at the roots.
The quotient identity for that jet and cancellation of the polynomial then
give the claimed agreement.
