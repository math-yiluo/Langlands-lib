# Hermitian parameters from a spherical eigenvector

This local argument supplies the rank-two tuples for `KPRankTwoOrdinaryMomentsStatement`. For a common nonzero eigenvector, `PairedHecke.scalar_conj_adjoint` at indices zero and one gives the modulus of the determinant and the relation between the trace and its conjugate. The normalization of the first Hecke element is real. Solve the quadratic with these sum and product coefficients over the complex numbers. Both roots are units since the product has modulus one. The resulting Satake evaluation agrees with the given character on the three standard elements, so `IsSatakeCharacter.unique` identifies them.

For `eval_ordinaryTest`, the induced homomorphism of unit groups takes integral powers of the last Hecke element to integral powers of the determinant. Multiplicativity and `eval_U` give the trace factor.
