# From matrix identities to points and tangent vectors

The matrix coefficients of finite dimensional representations span the coordinate algebra of an affine group scheme over the field, by `Lie.exists_representation_coefficient_span`. Induction on this span gives extensionality for rational points and tangent vectors. The matrix identities are used entrywise, using finite product topology for convergence and summation.

For `exists_rational_exp`, the translation derivation associated with the given tangent vector has iterates whose evaluations at the identity on each matrix coefficient give the corresponding entry of a matrix power. Summability in every representation therefore implies summability on every coordinate. The algebra homomorphism of `CoordinateSeries` defines a rational point, with the matrix series as its values. Extensionality makes it unique.

For `exists_tangent_limit`, extend convergence of the matrix difference quotients to every coordinate by the same span argument. The derivation obtained in `CoordinateSeries` corresponds to a tangent vector via `kernelDerivationEquiv`. Its differential in each representation is the prescribed limit.
