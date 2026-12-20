# Central torsion at the remaining place

`KPLastPlaceTorsionStatement` applies when the number field contains a primitive $n$-th root of unity and a cuspidal realization with central character is spherical at infinity. Fix one finite place $w$. Suppose that at every other finite place either the realization has a nonzero integral fixed vector or the corresponding local central character is trivial on $\mu_n$. Then the central character at $w$ is trivial on $\mu_n$ as well. The conclusion uses the specified identification of the two finite completion models.

## Proof

`lastPlace_torsion` proves the underlying statement for continuous characters of the ideles trivial on principal ideles. A given local root lifts to a root in the number field because the field contains all the roots. Evaluate the character on the associated principal idele. By continuity, the local factors have product one. By hypothesis every factor away from the chosen place is one. Uniqueness of the product gives the required value there. This argument accommodates a principal idele with infinitely many nonidentity components.

`kpLastPlaceTorsion` applies the result to the central character. The local triviality at infinity and at finite places with an integral fixed vector follows from `KPTraceLinearCentre`. At the other places the hypothesis gives it after transport through the completion isomorphisms.

This is an internal consequence of the factorization of an idele as a convergent product of local inclusions and the central action on spherical vectors.
