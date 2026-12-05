# The quadratic resolvent on the horizontal edges of a singleton shift

`intervalLineQuadraticParameter` is the sum of the squares of the complex
block parameters on the centre line. Each block parameter includes its
real interval exponent. `re_intervalLineQuadraticParameter` writes the
real part as the squared norm of the real centre coordinates minus the
squared norm of the imaginary centre coordinates, plus the sum of the
squared interval exponents. The cross terms with the real centres
vanish because the exponents sum to zero on every interval.

`differentiableOn_singletonHorizontalResolvent` covers the two horizontal
edges in the truncated singleton contour shift. On either edge, the
imaginary centre has norm \(R\) by the unit-line isometry. The real centre
norm is bounded by the norm of the base point plus the larger absolute
value of the two real endpoints. This bounds the real part of the
quadratic parameter by the square of that real bound plus the exponent
term minus \(R^2\). Given joint integrability of the unweighted edge
density, the complex spectral Cauchy integral is holomorphic to the right
of this bound. Fubini identifies it with the iterated horizontal edge
integral.

The estimate specializes the quadratic-resolvent argument following
formulas (7.w) and (7.x) in Langlands, *On the Functional Equations
Satisfied by Eisenstein Series*, §7. Mœglin and Waldspurger cite that
argument to remove the truncation in *Le spectre résiduel de GL(n)*,
§II.3, p. 649.
