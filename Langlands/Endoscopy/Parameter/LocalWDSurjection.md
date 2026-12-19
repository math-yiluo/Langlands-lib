# Representing a native class by an L-parameter

`localWDClass_surjective` is the existence half of the geometric coordinate
comparison in `LocalWeilDeligne`. The proof constructs matrix coordinates for
the lift of `BlockDeligne` and checks the conditions in `LocalGL` directly.

Let $(r,N)$ be a native parameter on $A$ with rank $n$. For the lift $\rho$
choose a basis identifying $A$ with $\mathbb C^n$. Conjugation followed by
`Matrix.toLinAlgEquiv'.symm` is an algebra isomorphism $m$ from endomorphisms
to matrices. The group homomorphism $m\circ\rho$ takes values in units.
Semisimplicity on the Weil subgroup is invariant under the basis change.
For each matrix entry take the corresponding basis vector and coordinate
functional in the coefficient property of $\rho$. It gives both the polynomial
required in `AlgebraicL` and, by uniqueness of the derivative, the equality
`deligneMonodromy ψ = m A.monodromy`.

For continuity, `localWeilContinuity` first turns open inertia kernel for $r$
into openness of $\ker r$ in the Weil group. Its intersection with inertia is
an open identity neighborhood. The geometric norm equals one on inertia, so
the graph there is $(w,1)$. Thus the matrix Weil restriction is the identity
on this neighborhood, which proves continuity at one and hence everywhere.

Finally `ULift.moduleEquiv` followed by the inverse basis identification
intertwines `wdCoordinates` with the original endomorphisms. The graph and
derivative identities turn this map into an equivalence of pairs. Passing to
the rank subtype of the quotient proves the assertion for every class.
