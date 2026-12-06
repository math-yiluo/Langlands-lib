# Insertion coefficients for enveloping operators

For each tensor word, `insertionTensor` marks one letter at a time. The marked
letter goes in the Lie algebra factor. Its coefficient is the left evaluation
of the preceding letters followed by the reverse right evaluation of the
following letters. The tensor algebra lift implements this recursion on a
pair consisting of the insertion coefficient and the right evaluation.

`insertionEvaluation_insertionTensor` replaces each marked letter by the
difference of the two evaluations on that letter. The induced map on the
recursion intertwines each letter with left multiplication. This gives the
telescoping identity when the left and right evaluations commute across their
two factors. The same generator computation gives the commutator and group
covariance identities `insertionAdjoint_insertionTensor` and
`map_insertionTensor`. These formulas extend the insertion used for quadratic
elements in `WignerLemma` to words of arbitrary degree.
