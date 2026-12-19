# Finite-dimensional families of cyclic coefficients

For a vector $v$ in a complex Hilbert space with a norm-preserving group
representation $\rho$, consider the functions
$$
g\longmapsto \langle \rho(g)v, A v\rangle
$$
as $A$ varies through the bounded operators commuting with the action.
`HasFiniteCyclicCoefficients` says they all belong to a common
finite-dimensional subspace of the function space. This internal criterion
is motivated by the passage between the determinant-power blocks of a Levi
and the full blocks. It is derived from the projection criterion
`Langlands.Analysis.mem_discretePart_of_starProjection_mem`.

* `restrict` extends an operator on a closed invariant subspace containing
  the vector by zero on the orthogonal complement. The extended operator
  commutes with the full action and has the same coefficient.
* `mem_discretePart` restricts to the closed cyclic subspace of $v$.
  In that space $w\mapsto (g\mapsto\langle \rho(g)v,w\rangle)$ is injective
  by density of the orbit span. The preimage of the given finite-dimensional
  space is therefore finite dimensional and contains every orthogonal
  projection of $v$ to a closed invariant subspace. The projection criterion
  gives discreteness there. Each irreducible summand of the cyclic space
  remains irreducible in the ambient space, so the conclusion passes back
  by closed linear span.
* `map` transports the criterion through a bounded intertwiner $T$. Unitarity
  makes the adjoint an intertwiner in the opposite direction, so one uses
  $T^* A T$ in the source commutant.
* `of_finite_translates` uses a homomorphism $f:H\to G$ and finitely many
  elements $r_j$ centralizing its image. For each $g$ suppose there are
  $j,a,c$ independent of $A$ with coefficient at $g$ equal to
  $c\langle \rho(f(a))v,\rho(r_j)A v\rangle$. These new operators commute
  with $H$. If the criterion holds for $H$, the full coefficients belong
  to a linear image of finitely many copies of its coefficient space.
  The scalar may vanish, allowing coefficients supported on a proper subset.
