# Regular shifted weights for lower Verma central characters

`IsLowerWeightVector` records that the strictly lower matrix units kill a
vector and that the diagonal matrix units act on it by the given weight.
`exists_isLowerWeightVector` finds a nonzero such vector in a nonzero
finite-dimensional subspace stable under the lower triangular operators.
It maximizes the real part of an eigenvalue of the grading operator
\(\sum_i i E_{ii}\) and takes a simultaneous diagonal eigenvector in that
eigenspace. The strictly lower matrix units raise the grading eigenvalue.

In a finite-dimensional module the matrix units in any two distinct
coordinates give an \(\mathfrak{sl}_2\) triple. The finite-dimensional
\(\mathfrak{sl}_2\) integrality theorem gives
\(\lambda_j-\lambda_i\in\mathbb Z_{\ge 0}\) on a nonzero lower weight
vector when \(i<j\). Consequently the shifted coordinates
\(\lambda_i+i\) have strictly increasing real parts.

`injective_re_shifted_of_same_centralAction` extends the distinctness of
these real parts to a lower weight in another module with the same scalar
central action. The two lower Verma characters agree, and
`VermaShifted.character_eq_iff` identifies their shifted coordinates
up to permutation.
