# A moving unit orbit from the initial chamber heights

The deformation formula of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.5, pp. 194–196, uses a modified weight at
the starting Levi and ordinary weights at larger Levis. This construction
in the common Euclidean space of a `LeviRootRow` gives the weights for one
such interval from a single family of heights.

For $L\le H$, `HeightOrbit` specifies the moving point $p(a)$, a subgroup
$Z$ centralizing every $p(a)$, the character trivial on $Z$ and the compact
subgroup of the unit test, and linear automorphisms for the discriminant.
The compact subgroup has Haar mass one. The negatives of the initial
heights at each $g$ form a positive orthogonal set. Left translation by
$z\in Z$ must add a common vector to the heights on the parabolics.

`RootList` lifts each direction $x_i$ to a root in the row at $H$ whose
projection to the starting center is $x_i$. One linear map takes the
integral characters in real coordinates to the directions. A nonzero
direction must have an allowed character. Thus independence of a basis
of directions implies independence of the corresponding characters,
which proves `RootList.permitted`. A zero projection can never occur in
such a basis.

`projectedChambers` supplies heights for each intermediate Levi and
`projectedInvariance` shows the resulting weights agree at $zg$ and $g$.
To prove `modified_invariant`, expand the modified weight at both points
by `signedLevi`. The signed coefficients are identical term by term,
so invariance of each projected weight suffices. This argument requires
positivity only before modification. It allows the modified integrand to
descend to $Z\backslash G$ in `orbit`.

`deformation` uses those same heights, the unit test and the twisted
discriminant factor. When joins of Levi indices correspond to intersections
of center spaces, the identity isometry and identity map on the root list
supply `embedding` and `rootMap`. The resulting `movingValues` criterion
still requires the two quotient charts, equality of the generic ordinary
values with the projected integrals, and normalization of the unshifted
value by the limit of the modified integral along positions tending to one.
