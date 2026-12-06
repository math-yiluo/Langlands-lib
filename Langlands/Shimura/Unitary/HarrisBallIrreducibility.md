# Irreducibility of the weighted Harris ball representation

Let the coefficient space be a nonzero finite-dimensional complex inner-product
space with a regular Levi action that is irreducible on the stabilizer of the
origin. The section weight is the value of the Levi action on the trivialization
matrix. Under these assumptions, `isTopologicallyIrreducible_ballUnitaryPolynomialAction`
proves topological irreducibility on the weighted polynomial closure in the
invariant \(L^2\) space.

The map `ballPolynomialConstant` embeds the coefficient space as the degree-zero
subspace. The Levi factor of a stabilizer element is independent of the ball
coordinate, so this embedding intertwines the compact actions. Orthogonal
projection to degree zero computes the inner product against weighted constants.
If the coefficients against all constants vanish on every translate of a vector,
then every translated origin evaluation vanishes. The reflections through
interior points and the norm covariance of evaluation give vanishing at every
interior point. Interior evaluation gives the original \(L^2\) representative
almost everywhere, so the vector is zero.

The orthogonal projection onto a closed invariant subspace commutes with the
unitary action. The phase rotation identifies degree zero as an eigenspace, so
the projection preserves the constants. The intersection with the constants
corresponds to an invariant subspace of the coefficient space. Compact
irreducibility makes that intersection either zero or the whole space of
constants. In the first case, self-adjointness makes every translate of each
vector in the invariant subspace orthogonal to the constants. In the second
case, the same argument applies to the kernel of the projection. Separation by
translated constant coefficients gives the required alternatives.
