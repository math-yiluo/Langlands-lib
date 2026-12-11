# The trace Casimir of the complexified compact Lie algebra

The complexified compact Lie algebra is the fixed algebra of the complex-linear Cartan involution. This follows by taking real and imaginary coefficients in the complexification. A basis of eigenvectors for the involution gives a basis of the fixed algebra by retaining the vectors of eigenvalue \(1\).

`kAlgebraTraceForm` restricts the ambient complex trace form to the complexified compact Lie algebra. The restriction is invariant and nondegenerate. The conjugate-linear dagger preserves the compact subalgebra and pairs each nonzero vector with a vector on which the trace form is nonzero.

`kAlgebraTraceCasimir` is the central Casimir for this restricted form. The compact directions of an adapted basis orthonormal for `R.lieTraceForm` have trace-dual vectors \(-2(1\otimes Y_i)\). Expanding the compact Casimir in this basis identifies its action with `compactTraceCasimirSummand`, the compact sum of squares in the tensor Casimir calculation in Knapp, *Representation Theory of Semisimple Groups* (1986), p. 464.
