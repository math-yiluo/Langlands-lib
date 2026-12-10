# Real dimension of the regular norm-one matrix centralizer

`HarrisNormOneMatrixCentralizerRankStatement` gives real dimension
\(n\,|\operatorname{Hom}(E,\mathbb R)|\) for the fixed subspace of
the adjoint action of a regular semisimple norm-one point on the norm-one
matrix Lie model. Membership in this subspace is equivalent to commuting
with the matrix realization of the point.

The proof uses the real form in `HarrisNormOneTemperedComplexification`
to identify the real dimension with the complex dimension of the kernel of the
product adjoint defect. At each real place the characteristic polynomial has
distinct roots, so `BaseChange.finrank_ker_adjointDefect` gives dimension \(n\)
for the complex kernel at that place. Taking the product of those kernels
adds their dimensions. An injective parametrization of this dimension whose
image commutes with the point therefore gives a linear equivalence onto the
real fixed subspace.
