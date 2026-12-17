# The fiber of the multiplier character over one

Write $D_n$ for `restrictedNormMultiplierGroupScheme k F E n`. Its points
are described in `SimilitudeNormMultiplierScheme` by pairs $(z,c)$ on the
relative global sections of a test scheme. The equation is
$z\bar z=c^n$, with the scalar included in the extended center.

The equation for $D_0$ imposes $z\bar z=1$ and leaves $c$ free.
`normMultiplierFiberHom` sends a point of $D_0$ to $(z,1)$ in $D_n$.
The formula preserves products and commutes with restriction of test
schemes by `restrictedNormMultiplierPointsEquiv_naturality`, so
`homOfPoints` gives a group scheme homomorphism.

`normMultiplierFiberHom_range` identifies its image on each test scheme
with the kernel of `restrictedNormMultiplierCharacter`. Indeed, the
character reads off the second coordinate. When that coordinate is one,
the same pair already satisfies the exponent-zero equation, giving a lift.
This parametrization permits approximation in the fiber using the torus
$D_0$.
