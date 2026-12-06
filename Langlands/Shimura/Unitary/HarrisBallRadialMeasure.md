# The radial density of the Harris ball

For the negative-line ball in \(\mathbb C^r\) with \(r>0\),
`harrisBallRadius` assigns the parameter \(t=\operatorname{artanh}|z|\).
`exists_harrisBallRadius_lintegral` gives the pushforward of
`ballMeasureOnSubtype` by this parameter. On \(t>0\) it has density
\(\sinh(t)^{2r-1}\cosh(t)\) with respect to Lebesgue measure, multiplied
by a finite positive constant. The same constant applies to every
nonnegative measurable radial integrand.

The proof transports affine volume to the complex Euclidean space and
uses the additive Haar polar-coordinate theorem
`Measure.measurePreserving_homeomorphUnitSphereProd`. Its sphere measure
has finite positive mass, and the real dimension \(2r\) gives the radial
factor \(u^{2r-1}\) for \(u=|z|\). The ball measure contributes
\((1-u^2)^{-r-1}\) on \(0<u<1\). Substituting \(u=\tanh t\) contributes
the derivative \(\cosh(t)^{-2}\) and yields the claimed density.

`harrisBallRadialDensity_bounds` compares this density on \(t\ge1\)
with \(\exp(2rt)\). It bounds \(\sinh t\) between positive multiples of
\(\exp t\) on this ray using the exponential formula for \(\sinh t\),
and uses the corresponding bounds for \(\cosh t\).
