# Reflection point norms for a single inversion

The ordinary point test in the Weyl comparison for Mœglin–Waldspurger
I.6.3(13) needs a norm for each point and trivial cochain values at the
reflection, up to independent shifts. `ShiftedPointNorm.test` combines
these conditions. `Coordinates.shiftedPoint` pulls such a point norm
back after two shifts by using the algebraic coordinate change. Regularity
of the original shifted cochain is required, and the remaining cycle laws
follow from the cocycle and differential identities.

Suppose the reflection has one negative direction, fixes that index and
acts trivially on scalars. Assume that every scalar has a square root.
`RootSigns.Coordinates.norm_point` lifts an original point norm
$v=t\,s(t)$ to a norm for $(v,1)$. The root value of $v$ is one. At the
negative index choose a square root of the inverse root value of $t$.
It cancels the triangular term in the point action. All other auxiliary
coordinates of the norm witness are one.

`point_norm` assumes that the original word ratio belongs to the single
coroot image. Its product with the inversion argument is still in that
image. The coroot of a square root of the combined parameter is inverted
by the reflection and has trivial differential. Shifting by this element
kills the reflection value and preserves the point norm.

`SignedAction.Words.shiftedPoint` uses this calculation in a changed
chamber. It requires compatible chamber elements and section labels, a
normalizer ratio in the indicated coroot subgroup there, the original
torus point norm, the equivariant argument and sign identities, and
regularity of the corrected cochain and its boundary translates. The
ratio formula identifies the residual cochain, and reversing the coroot
does not change its image. The explicit boundary for reorientation and
the coroot shift therefore give the required condition in the original
coordinates. No compatibility of logarithmic supports is needed for this
particular point test.
