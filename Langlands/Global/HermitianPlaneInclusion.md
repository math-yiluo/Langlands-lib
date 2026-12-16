# A common plane stabilizer for the coefficient levels

Fix a symmetric unit $t$. In the Hermitian triple with coefficient $t$, the
stabilizer of the first vector acts by isometries for any other coefficient
$a$. Indeed, pairing that vector with $x$ gives $t x_1$. Hence an isometry
fixing the vector preserves $x_1$ by cancellation. Subtracting the line term
from the preserved pairing leaves precisely the hyperbolic plane term. This
proves `mem_frameUnitary_of_fix_first` over the coefficient ring.

`framePlaneInclusion` keeps the two underlying linear automorphisms of the
adelic stabilizer at level $t$ and regards them as isometries for $a$.
This is an injective continuous homomorphism since the embeddings into the
general linear groups do not change. The chosen coefficient representative is
the first vector, and inverse evaluation fixes it precisely when evaluation
does. If $a$ is also a unit, interchanging $a$ and $t$ gives the reverse
inclusion on stabilizers. This proves `framePlaneInclusion_range`.

`framePlaneInclusion_comap` identifies the pullback of the rational diagonal
with the original rational subgroup. The fixed-vector condition descends by
`extendFrameUnitary_extension` and injectivity of `frameDiagonal`. The local
change of coefficient can therefore be applied over the rationals in either
direction. Scalar extension uses only the underlying linear equivalence.

For a simple rational algebra with every nonzero element a unit and an
involution of the second kind, `exists_framePlane_mass` uses
`hasFiniteFrameStabilizerVolume` at $t$ to choose a Haar measure $\kappa$ and
positive finite covolume $v$. For a normalized frame family at $a$ and any
such Haar measure and finite domain mass, the theorem
`IsNormalizedFrameFamily.plane_rectangle_ratio` gives
$$
  \mu(R)\,v=\mu(D)\,(\kappa(E)\,\xi_a(O)).
$$
Here $D$ is the ambient rational domain, $\xi_a$ the coefficient fiber
measure and $R$ an orbit rectangle with stabilizer and base sides $E,O$.
The hypothesis requires measurable $R,O$ and positive finite ambient and
product masses. The proof uses `HasFiniteDomainMass.rightInvariant`, the
pullback identity and `IsNormalizedFrameFamily.rectangle_ratio`.
