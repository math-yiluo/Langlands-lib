# Evaluating strict coinvariant bounds in one split direction

`GKModule.splitDualEigenspace` is the eigenspace of the transpose of
`nilradicalQuotientSplit` for one element of the split part and one scalar.

An ordinary nilradical quotient has commuting split actions by
`commute_nilradicalQuotientSplit`. Assume it is finite-dimensional. For an
eigenfunctional of one split element on this quotient,
`exists_split_weight_of_evaluation` realizes the same scalar at that element
as the value of a simultaneous split weight.

The proof restricts the transposed split actions to the given eigenspace and
uses `exists_common_eigenvector_of_finrank_eq`. The chosen eigenfunctional
is nonzero, so the addition and real scalar multiplication laws for
`nilradicalQuotientSplit` imply those same laws for the eigenvalues.
Precomposition with the quotient map gives a functional on the original module.

`HasStrictCoinvariants.lt_re_of_coinvariantWeight` applies this observation to
an `IsCoinvariantWeight` functional for positive root spaces containing the
complex nilradical. The Cartan need only contain the tested split element.
The defining strict inequality of `HasStrictCoinvariants` on the simultaneous
weight bounds the real part of the original Cartan weight at that element.
