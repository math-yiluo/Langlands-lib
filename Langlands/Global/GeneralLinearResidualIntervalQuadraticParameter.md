# The quadratic parameter in interval coordinates

`intervalBlockQuadraticParameter` sums the squares of the complex block
parameters in the interval arrays. `intervalBlockQuadraticParameter_eq`
expands this as the sum of the length-weighted squares of the centres
plus the sum of the squared real exponents. The cross terms vanish by
`sum_intervalExponent`. On the imaginary centre space this parameter
equals the exponent sum minus the squared Euclidean norm.

`intervalLineQuadraticParameter_singletonPole_join` identifies the same
parameter at a singleton crossing with its value in the joined
coordinates. The affine join concatenates the two affected arrays and
preserves each other array. Splitting the finite sum over the
concatenation proves equality of the quadratic parameters and hence
of their resolvent multipliers wherever defined.

Mœglin and Waldspurger use the interval joins in *Le spectre résiduel
de GL(n)*, §III.6, p. 660, and invoke Langlands's quadratic-resolvent
argument to remove the truncation in §II.3, p. 649. The identity above
gives the compatibility of the multiplier with the interval join.
