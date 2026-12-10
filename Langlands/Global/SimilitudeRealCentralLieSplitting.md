# The trace-orthogonal central splitting of the real skew subspace

For a rational algebra with involution, `realCentralSkew` is the scalar extension of
the rational central skew subspace. Its elements commute with the real algebra.
A Hermitian twist preserves this subspace.

For a finite-dimensional simple rational algebra, `realSkewSumEquiv` identifies
the real skew subspace with the product of `realCentralSkew` and the real scalar
extension of `rationalSpecialUnitaryLie`. The equivalence sends a pair to its
sum. The two summands are orthogonal for the regular trace form.

The decomposition extends the rational one in `SimilitudeCentralLieSplitting`.
Flatness identifies the extended skew subspace with the kernel of the real
involution plus the identity. Scalar extension preserves the sum, and disjointness
follows by extending the inclusion of the special unitary subspace into the
quotient by the central skew subspace. The commutation identity follows on pure
tensors from centrality over the rationals. Bilinearity and
`regularTrace_one_tmul` extend trace orthogonality from the rational summands to
the real ones.
