# Inertia and definite dimensions

`HasInertia B n` records the signed difference of dimensions by imposing the `PositiveBound` inequalities on both signs of the real diagonal of a sesquilinear form. The positive subspace from one such pair of bounds is disjoint from the negative subspace from another. The dimension inequality for disjoint subspaces, used in both directions, proves uniqueness.

`exists_inertia` proves existence for a finite dimensional nondegenerate Hermitian form. Polarization supplies a vector with nonzero real diagonal in positive dimension. Its orthogonal hyperplane has codimension one and carries a nondegenerate restriction, since any vector in the ambient space differs from a vector in the hyperplane by a multiple of the chosen vector. Induction gives definite subspaces of complementary dimensions there. Adjoining the chosen line on the side of its sign gives the required dimensions in the original space.

This is the finite dimensional linear algebra behind the two signature bounds in the relative cohomology criterion.
