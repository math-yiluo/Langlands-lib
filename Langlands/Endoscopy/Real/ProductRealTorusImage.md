# Standard representation of the elliptic composition

Let $f$ satisfy `IsEllipticLift` in degree $2(m+1)$. For any compact torus
cocycle $c$ in this degree, `TorusCocycle.composed` applies $f$ to its
elliptic section in chamber order. This gives a section of the orthogonal
L-group. On the normalized cocycle of strictly decreasing positive weights
with a final zero, `composed_ofWeights` recovers `IsEllipticLift.sectionOf`
by `elliptic_shifted`.

`composed_image` identifies the standard orthogonal action of this section
with the matrix representation `c.lift` of `ProductRealTorusLift`. The proof
works for all the cocycles in this construction.

1. For `ofCharacter θ` the cocycle value depends only on the complex part of
   the Weil element. The half-sum factor in `IsEllipticLift` agrees with the
   correction to the restriction of this cocycle by `chamberOrder_rho`.
   The two-dimensional action for the corrected character is therefore the
   action for the half sum followed by scaling the hyperbolic pair. Expanding
   `twoDimensionalAction_apply` proves this also for the component of $j$.
2. Compose `torusPairs` with the inverse of `evenBasis`. The preceding action
   identity and `planeProjection_action` show that this map intertwines the
   two representations on every plane.
3. For general $c$, the normalized representative of its descended character
   is cohomologous to $c$. By `cohomologous_iff_elliptic`, a dual torus
   element intertwines their elliptic sections. Its image under $f$ and the
   standard map transports the orthogonal action. `lift_class_congr` supplies
   the matching general linear equivalence on the column side.

The orientation question for comparison with a separate orthogonal section
is distinct from this identification of the matrix action.
