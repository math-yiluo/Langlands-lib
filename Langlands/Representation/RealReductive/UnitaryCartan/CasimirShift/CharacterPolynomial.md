# The Jacobi–Trudi polynomial on matrix entries

For a square matrix \(M\) over a commutative ring, `matrixCompleteSeries M` is
the inverse of \(\det(1-tM)\) in the formal power series ring. The constant
coefficient is one, so this construction commutes with every coefficient ring
homomorphism. Over \(\mathbb C\), Mathlib identifies \(\det(1-tM)\) with the
reverse of the characteristic polynomial, and `matrixCompleteSeries_complex`
identifies this inverse with the field power series inverse.

`matrixJacobiTrudi α M` is the determinant whose \((a,b)\) entry is the
coefficient of index \(\alpha_a-a+b\) of this inverse, with negative indices
assigned zero. Taking the matrix of coordinate variables and specializing via
`MvPolynomial.eval` proves that this determinant is polynomial in the entries
of \(M\). The identity \(\operatorname{charpoly}(AB)=\operatorname{charpoly}(BA)\)
implies invariance under similarity.

If the reverse characteristic polynomial factors as \(\prod_a(1-z_a t)\),
`matrixJacobiTrudi_eq_eval` identifies the determinant with the symmetric
Jacobi–Trudi polynomial evaluated at \(z\). The proof specializes the identity
`completeSeries_mul_elementaryProduct` from `SymmetricGeneratingSeries`, uses
uniqueness of the series inverse, and then applies
`seriesJacobiTrudi_map` from `CompleteCauchySeries`. For a diagonal matrix the
required product follows from the determinant of a diagonal matrix. Both
identities allow repeated roots and empty matrices.
