# A Weyl orbit constraint on scalar covariants

Take an injection $j:Q\to L$ of finite dimensional complex Lie algebras,
a split Cartan $H$ of $Q$, and a real regular $X\in H$. Let $V$ be an
$L$-module. Assume its restriction to $Q$ is locally finite and satisfies
`HasDisjointSubspaces`, meaning that for each proper invariant subspace there
is a nonzero invariant subspace disjoint from it.

`OppositeConditions` requires a subalgebra $A\subseteq j(Q)$ to contain the
images of $H$ and the negative root spaces and a linear form $\chi$ on $L$
to vanish on those negative root spaces. Put $\nu=\chi\circ j|_H$.
If the scalar $(A,\chi)$-covariants on a `VoganLieResolution` of $V$ are
not acyclic, `OppositeConditions.weyl_of_not_acyclic` gives a highest weight
$\mu$ of the restriction, with a nonzero highest vector, and a root reflection
group element $s$ such that

$$s(\mu+\rho(X))=\nu+\rho(X).$$

The proof combines the resolution criterion with the Harish-Chandra
isomorphism. The sum of the central eigenspaces is stable. If it were proper,
a disjoint nonzero invariant subspace would contain a highest vector by
`highest_of_stable`. This vector belongs to a central eigenspace by
`IsHighest.mem_centralSpace`, a contradiction. Thus `centralSpace_span` lets
us apply `centralSpace_of_not_acyclic`. Choose a highest vector of weight
$\mu$ in the resulting joint eigenspace. Its central character has parameter
$\mu+\rho(X)$.

For every central element $z$, apply `transpose_eigen_center` to the left
regular action on $U(Q)$ at $-X$. Evaluating at $1$ shows that each functional
in the covariance test kills $z$ minus its scalar at $\nu-\rho(-X)$.
The detected central character must therefore be the character at
$\nu+\rho(X)$. The equality criterion `highestWeightParameterCharacter_eq_iff`
gives the reflection group element.
