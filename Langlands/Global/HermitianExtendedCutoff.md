# Product bounds for the hyperbolic cutoff

`planeProductTest` multiplies a real test on the diagonal block by two
copies of the same real coefficient test on the hyperbolic plane and a
complex test on the finite variables.

`norm_planePhaseIntegral_cutoff` gives a bound at each symmetric unit
frequency. Suppose the repeated test is continuous, compactly supported,
nonnegative and has nonnegative Fourier transform for an additive Haar
measure. Multiplying the product by a continuous function of the first
hyperbolic variable with values in $[0,1]$ can only decrease the modulus
of that phase coefficient. The proof adapts `HermitianProductCutoff` to
an arbitrary finite diagonal block. The phase splits into three factors
for the block, the hyperbolic pair and the finite variables. After Haar
rescaling and product integration, the only factor that changes is the
hyperbolic one. Its character is additive in the last variable, so
`HasNonnegativeFourier.norm_integral_cutoff` applies.

`exists_planeProductTest_majorant` constructs such a product dominating
the norm of a continuous compactly supported test by its real part. It
assumes a nonempty block with invertible symmetric coefficients, a simple
algebra in which every nonzero element is a unit, and an involution of the
second kind. Smooth nonnegative bumps from `exists_fourier_positive_bump`
are strictly positive on the corresponding real projections of the support.
The quotient of the norm by their product is bounded above on that support.
A nonnegative upper bound times the indicator of a compact open subgroup
containing the finite projection gives the finite test. The product is a
compact open plane test with a real-place Schwartz factor, so its
integrability and absolute phase summability follow from the Wigner test
criterion and `summable_planePhaseIntegral_wigner`.
