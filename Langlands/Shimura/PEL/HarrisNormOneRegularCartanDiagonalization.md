# Complex diagonalization of a regular Harris norm-one point

`harrisNormOneRegularCartanDiagonalization` gives a tuple of invertible complex
matrices that simultaneously puts the matrix of a regular norm-one point at
each real place into diagonal form. The entries are distinct within each block
of the common size \(n\). The basis change is for the complex matrix realization
`normOneConjugatedMatrixRealization`.

Regular semisimplicity is defined by the absence of repeated characteristic
roots in every block. Over \(\mathbb C\), this makes each characteristic
polynomial separable. Cayley–Hamilton then makes each matrix semisimple, and
`exists_unit_mul_eq_diagonal_of_isSemisimple` supplies a diagonalizing basis.
`charpoly_roots_eq_of_mul_eq_diagonal` identifies the diagonal entries with the
characteristic roots, including multiplicity, so the entries are distinct.
The inverse basis matrices form a single unit in the product matrix algebra.
