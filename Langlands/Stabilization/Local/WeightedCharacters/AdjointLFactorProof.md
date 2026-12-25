# From adjoint summands to partial Euler products

`adjointLFactorization` proves `AdjointLFactorizationStatement`. It makes
explicit the step from the reindexed direct sum to the equality of partial
L-functions in Mœglin–Waldspurger, vol. 2, X.4.1, p. 1177. The functions
for the nonzero endoscopic summands enter with their continuations.

## Local polynomial identity

For two disjoint invariant subspaces $U$ and $V$, the addition map from
$U\times V$ is injective since the two inclusions have disjoint ranges.
Its image is $U+V$. This gives a linear equivalence which intertwines the
product of the two restricted operators with the restriction to $U+V$.
`Langlands.LocalFactor.eulerPolynomial_conj` and `eulerPolynomial_prodMap`
therefore give the polynomial identity for two summands. Induction on a
finite independent family adds a subspace disjoint from the sum already
formed. The empty family gives the polynomial $1$ on the zero subspace.

`adjointWeightDecomposition` supplies independence, spanning, finite support
and preservation by Frobenius. The supremum over the finite support is the
full weight space since each omitted subspace is zero. Applying the finite
family argument to each Frobenius action gives the required polynomials.

## Analytic argument

`HasPartialL.prod` uses the finiteness of the family to put the Euler
products on a common right half-plane. Polynomial evaluation respects finite
products, and taking reciprocals commutes with the finite product. All the
denominators there are nonzero. The convergence assertion follows from
`hasProd_prod`, which multiplies finitely many convergent products over the
places. The value is nonzero on that half-plane, and the finite product of
the continuations is meromorphic on the plane.

`HasPartialL.unique` compares two such continuations. They agree on a
common right half-plane by uniqueness of limits. Their meromorphic
difference has infinite order at an interior point. Since the plane is
connected, `MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected`
propagates infinite order to every point. This gives equality on punctured
neighborhoods and applies in particular to the product just constructed.
