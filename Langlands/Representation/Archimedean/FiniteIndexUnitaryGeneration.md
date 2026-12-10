# Operator sums and closed invariant generation at finite index

Conjugating an operator that commutes with the subgroup action depends only on the left coset of the conjugating element. The operator `finiteIndexConjugateSum` is the sum of those conjugates over the finitely many left cosets. Left translation permutes the cosets, so the sum commutes with the full group.

For a topologically irreducible unitary action, the sum is scalar by `exists_eq_scalar_of_unitary_commute`. When the operator is the orthogonal projection onto a nonzero closed subgroup-invariant subspace, each conjugate contributes a nonnegative real part to its quadratic form. Evaluating at a nonzero vector in that subspace, the identity coset contributes the squared norm of the vector. The real part of the scalar is therefore at least one.

Let a group act topologically irreducibly and unitarily on a complex
Hilbert space. For any finite-index subgroup, each dense set of vectors
contains a finite subset that generates the Hilbert space as a closed
invariant subspace for that subgroup.

Fix a nonzero vector and choose approximations from the dense set to its
translates by the inverses of a list of coset representatives. For any
closed subgroup-invariant subspace containing these approximations, apply
the sum of the conjugate projections onto its orthogonal complement to
the fixed vector. Its resulting norm is strictly smaller than the norm
of that vector if the approximations are sufficiently close. The scalar
bound then forces the complement to be zero.
