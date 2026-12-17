# From geometric lattices to étale subgroups

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.1.9–10,
pp. 138–139 and the proof of Proposition 8.1.13, p. 140, uses lattices
of geometric points to take quotients and refine them. This module states
the intermediate realization result `DiscreteLatticeStatement` without
proof.

Let $G$ be a commutative group scheme locally of finite type over a finite
field $k$. A subgroup $A$ of $G(\bar k)$ which is torsion-free, stable
under geometric Frobenius and of finite-index image in the geometric
component group is the image on geometric points of a `DiscreteSubgroup`
over $k$. For any two discrete subgroups, inclusion of their geometric
images induces a unique homomorphism commuting with the maps to $G$.
This second assertion has no index condition.

The reason for the étale formulation is that every geometric point is
defined over a finite extension. Frobenius stability therefore gives a
union of finite Galois orbits, each represented by the spectrum of a
finite separable extension of $k$. On their disjoint union, the group
laws and inclusion maps correspond to equivariant maps of geometric
points. The map to $G$ is injective on those points, and the source is
étale, so the map is a monomorphism. Existence of a scheme representing
the quotient is a separate question.
