# Mellin coordinates for the complex rank-one radial integral

The radial density associated with the complex rank-one weight
`(1 + r²)^(-u-1)` is `r (1 + r²)^(-u-1) dr`. On `r > 0`, the reciprocal
row norm `radialParameter r = (1 + r²)^(-1/2)` is a decreasing bijection
onto `(0, 1)`. With `t = radialParameter r`, its derivative is `-r t³`.
The identity `t^(2u-1) t³ = (1 + r²)^(-u-1)` absorbs the absolute
Jacobian into the radial density.

`radialIntegral_eq_mellin` uses Mathlib's one-dimensional change of
variables for its total integral with values in a complex normed space.
It identifies the radial integral against `F(t)` with the Mellin
transform of `F` restricted to `(0, 1]`, evaluated at `2u`. The upper
endpoint has measure zero. When the weighted amplitude is integrable
and the codomain is complete, the equality gives the ordinary Bochner
integral formula.
