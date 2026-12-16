# Discrete torsion-free subgroups and geometric orbits

This is a formulation of the freeness argument following Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Hypothesis 8.1.9, pp. 138–139, with
the geometric fibre comparison used for Proposition 8.1.13, p. 140.

`DiscreteSubgroup` consists of an étale group scheme over $k$, a monomorphism
of its underlying schemes over $k$ into the ambient group given by a group
homomorphism, and torsion-freeness on geometric points. Its `points` subgroup
is the image over the algebraic closure. In particular, the definition allows
Galois to act nontrivially on these points. `IsOrbitQuotient` says that the
map to the indicated scheme exhibits its fppf sheaf as the coequalizer of the
restricted action and the projection. `geometricMap` is postcomposition.

`LatticeOrbitStatement` concerns a locally finite type commutative group acting
on a locally finite type scheme over a finite field. If the geometric
stabilizers are quasi-compact, the restricted action is free on every scheme
test. For any represented orbit quotient the projection is surjective and
étale. It is surjective on geometric points, with a unique translating element
of the discrete subgroup between any two points over the same geometric point.

The geometric stabilizers have torsion points, so their intersection with
the subgroup on geometric points is trivial. On the stabilizer of the
restricted action, any nonidentity element would belong to the open complement
of the identity in the discrete group. A nonempty such locus, locally of finite
type, would have a geometric point. Freeness gives a unique transporter on
pairwise overlaps of local lifts in the quotient, making the projection
locally a product with the étale group. The module states these results
without a proof.
