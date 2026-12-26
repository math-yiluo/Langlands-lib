# Strong regularity for the algebraic inversion twist

This derives the regularity assertion used in [Inversion](Inversion.md)
from the geometric conditions in [Source](Source.md), following
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.3 p. 5 (`moeglin-waldspurger-2016-twisted-stabilization-1`).
Let $F$ be a field in universe zero. Use the automorphism $\theta$ of
$G=\mathbb G_m$ defined in [InversionTwist](InversionTwist.md).

Every rational $p\theta$ preserves a geometric Borel pair. In fact the
split torus after base change is both its own Borel subgroup and its own
maximal torus. It is smooth, connected and solvable. For either maximality
condition, a closed subgroup containing the whole torus has an inclusion
with a right inverse, hence the inclusion and this inverse are isomorphisms.
The two identity inclusions are preserved by the base change of the adjoint
automorphism.

On every test scheme the adjoint action is inversion, so a fixed point
satisfies $x^{-1}=x$, equivalently $x^2=1$. The universal property of the
torsion inclusion gives `represents`, identifying the full schematic
centralizer with $\mu_2$ (`signs F`). This group scheme is commutative.

Assume now that $F$ has characteristic zero. Since $2$ is a unit,
`muFiniteEtale` gives a finite étale group, in particular smooth and affine.
Its identity component is open and hence étale. The identity section of
this connected étale scheme over the field makes its structure morphism an
isomorphism by `isIso_of_connected_etale_section`. Thus all test points of
the component are the identity. It is isomorphic to the trivial group, a
split torus of rank zero, and its image on rational points is the bottom
subgroup (`neutral_eq_bot`). `regularModel` assembles the required data at
every $p$. No equality of the full and connected centralizers is used.
