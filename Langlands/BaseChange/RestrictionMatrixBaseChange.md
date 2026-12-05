# Restriction of scalars over coefficient algebras

The block construction of `restrictionEmbedding` replaces an entry by its
matrix of multiplication in a chosen basis. `restrictionMatrixOver` extends
this construction to a commutative coefficient ring and a free algebra.
Each matrix coordinate is a basis coordinate of a product. This description
proves faithfulness, commutation with coefficient maps carrying the basis and
its coordinates, and continuity for the module topology. The determinant of the
block matrix is the norm of the upper determinant by `Matrix.det_det`.

For the adelic centralizer of a regular restricted rational matrix, separability
of the characteristic polynomial supplies a rational cyclic vector. The
centralizer over the adele ring consists of polynomials in the restriction, by
the cyclic-vector basis. Each such element comes from an upper adelic matrix,
and faithfulness of restriction shows that the upper matrix corresponding to
the inverse is its inverse. The determinant identity and the comparison of the
algebra norm over adeles with the idele norm prove
`exists_ideleNorm_eq_det_of_commute_restriction`.
