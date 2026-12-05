# Smoothness and differentiation of the multiplier norm twist

`clozelMultiplierTwistSmooth e` multiplies each smooth function on
the product of the real and finite similitude groups by `|ν|^(e/2)`.
To prove smoothness in real coordinates, a linear functional taking
`1` to `1` recovers the multiplier from the product of the algebra
coordinate with its image under the involution. This quadratic
function is nonzero at every similitude. Its positive square root
after taking absolute value is smooth on the open set where the
quadratic function is nonzero. The finite component contributes a
constant on each real slice.

`clozelMultiplierLieCharacter` is `e/2` times the complex multiplier
coordinate and vanishes on Lie brackets. Along the exponential
of a real Lie element the real multiplier is the exponential of its
real multiplier coordinate. Differentiating the `e`-th power of its
positive square root gives `hasDerivAt_clozelMultiplierNormOnPoints_exp`.
The product rule along this curve and complex linear extension
give `smoothLie_clozelMultiplierTwistSmooth`, which adds the
multiplier functional to the Lie action before multiplication by
the norm twist.
