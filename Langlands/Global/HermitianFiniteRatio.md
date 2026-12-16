# Comparing line masses through finite orbit ratios

`HasFiniteFrameRatio` specifies a normalized frame family and a compact
subgroup of the finite adelic frame isometry group. Its projection at
the coefficient must have positive finite mass. The subgroup pulls back
to a prescribed restriction $D$ on the adelic plane stabilizer and
`frameFiniteRatio` gives a prescribed real number $x$. The finite line,
shift and skew measures used in this ratio are parameters.

Assume a simple rational division algebra with involution of the second
kind. Choose invertible symmetric coefficients, the corresponding line
twists and a real skew basis $β$ of size $m$. The finite line measures
are Haar. Use the same two additive Haar measures at the finite places
for the shift and skew groups.

`HasFiniteFrameRatio.line_mass_eq` assumes the same $D$ and the same
nonzero $x$ for both coefficients. It produces two real line Haar measures
with equal adelic rational domain masses after taking products with the
respective finite line measures. For each real measure the exponential
density for the twisted trace form is the reciprocal square root of the
absolute Gram determinant in the transported basis `lineBasis`.

The proof first uses `exists_nullBallVolume` and `plane_density` in
`HasFiniteFrameRatio.exists_scale`. With identical real additive measures
and a single plane Haar measure from `exists_framePlane_mass`, both plane
ball densities have numerator $2^m A x$, where $A$ is the positive
`frameNullAddFactor` for $β$. Their denominators are the relative orbit
scales. `HasRelativeOrbitDensity.unique` equates those scales since the
plane masses agree at every radius and the numerator is nonzero. Now
`HasFrameLineScale.line_mass_eq` cancels the common plane and translation
masses. The existence of matching finite ratios is a hypothesis.
