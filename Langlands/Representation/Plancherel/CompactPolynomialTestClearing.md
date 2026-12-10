# Denominator clearing by compact polynomial tests

`compactTestSectionValues_of_polynomialFamily` proves that a finite regular
combination of compact-picture sections has common local constancy in the
test variable. Each sample has a finite regular expansion in the character
variable. The proof uses the common stabilizer and covariance formula for each
fixed compact-picture section.

`exists_polynomialEvaluation_of_compactPolynomialTests` integrates those
samples when they are jointly locally constant in the test variable, have
common compact support, and are polynomial in the character. On a nonempty
open subset of the original parameter region, the theorem assumes that the
evaluated operator applied to the varying input agrees with the sample
integral under every algebraic linear functional. This agreement identifies
the image of the cleared numerator there with the original denominator
times the polynomial integral. Polynomial uniqueness gives the same
identity at every character, including a zero of the original denominator.

`CompactJacquetTestClearingStatement` uses the same sample and weak integral
hypotheses. It further requires the polynomial compact representative to
have the same ordinary Jacquet class as a prescribed scalar multiple of a
fixed input on the open set of integration. The evaluated operator must be
invariant under the subgroup defining the Jacquet quotient there.
`compactJacquetTestClearing` descends the evaluation through those relations
and proves that multiplying by the prescribed scalar clears the evaluation.
The conclusion is an equality over the whole character space after
multiplication by the original denominator.

This is the varying-input form of the compact-test continuation in
`ContinuedCompactTestEvaluation`. The proof uses the algebraic integral of a
compactly supported locally constant function, followed by uniqueness of a
polynomial family on a nonempty open set for a connected reductive parameter
group with continuous rational valuation projection. The cross-multiplied
identity is proved before any division.
