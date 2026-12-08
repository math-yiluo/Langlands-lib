# Completed scalars for block permutations

## Statements

`blockWeylNormalizingScalar` is the product of completed rank-one factors
over the inversions of a permutation of the blocks. Each pair is read in
source order. For an inversion `(i, j)` the scalar is evaluated at `s i − s j`
with the pair data for the labels of `i` and `j`.

The scalar for `u * v` is the scalar for `v` times the scalar for `u` on
the labels and parameters transported by `v⁻¹`. The module proves this
when the inversion counts add, and when the two factors on each cancelled
inversion multiply to one.

For a transposition of two coordinates with equal labels and parameters,
the scalar is `-1` when the self-pair factor at zero is `-1` and the pairs
through intermediate coordinates have reciprocal factors. Under the
reciprocity hypothesis on the inversions of the transposition,
`blockWeylNormalizingScalar_mul_swap_eq_neg` gives the resulting sign
change after right composition with any block permutation.

## Proof

The composition formulas apply the inversion-product identities in
`PermutationInversionComposition` to the completed rank-one scalar. An
inversion of the transposition of `i < j` is `(i, j)`, `(i, k)` or `(k, j)`,
with the latter two types indexed by `i < k < j`. This splits the product
into the self-pair factor and the products of reciprocal factors. Since the
transposition fixes the label and parameter functions on the equality locus,
the general scalar composition formula gives the sign change for `w * swap i j`.

## Origin

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (1989), §II.1(2)–(3)
give the scalar composition and opposite-factor identities. Page 655 in
§III.2 applies them to the transposition of equal parameters
(`moeglin-waldspurger-1989-residual-spectrum`). The module uses the
combinatorial inversion identities and assumes the rank-one reciprocity
and self-pair values at the evaluation point. `GeneralLinearResidualEqualityTranspositionScalar`
relates these hypotheses to the completed functional equations.
