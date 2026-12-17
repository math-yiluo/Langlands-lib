# Constancy over a power series ring

`Langlands.GroupScheme.Loop.reductiveConstant` shows that a reductive group
scheme $G$ over $K[[t]]$, for $K$ a field, is isomorphic to the pullback
of a reductive group over $K$. The proof takes the special fibre $H$ of
$G$ and compares $G$ to the pullback $J$ of $H$.

The argument uses the Library's étale splitting, classification of split
reductive groups, geometry of automorphisms, and Henselian section theorem.
First, two reductive groups over an affine local base that become isomorphic
over a common field-valued point admit a smooth isomorphism scheme.
Choose an étale splitting chart for the first at the closed point, then a
splitting chart for the second above a chosen lift of that point. The
composite is surjective since it is open and hits the closed point.
Passing to the residue field of a point above the given field-valued point
exhibits an isomorphism of the two split groups there. The split
isomorphism theorem gives an isomorphism on the common chart. The relative
adjoint quotient and pinned automorphism geometry now give an isomorphism
scheme. Its smoothness is checked étale locally by identifying the
isomorphism functor with the automorphism functor using that isomorphism.

For $G$ and $J$, reduction along the constant coefficient map gives the
required field isomorphism because the composite $K\to K[[t]]\to K$ is
the identity. The corresponding point on the smooth isomorphism scheme
lifts to a section over the Henselian ring $K[[t]]$. The representing
property turns this section into the desired isomorphism.
