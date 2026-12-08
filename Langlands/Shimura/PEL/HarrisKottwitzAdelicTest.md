# Adelic extensions of the Harris norm-one test

Harris's norm-one test in Kottwitz's pseudo-stabilization uses a real test on
the norm-one slice and a finite Schwartz–Bruhat function. The positive scalar
in the finite scale correction contributes a character factor to the finite
test. The theorem `exists_adelicTestFunction_canonicalNormOneAverage` realizes
the resulting product as an average in the whole-adelic test space. The
construction follows from the real split-centre decomposition and the
positive-torus average in `canonicalNormOneAverage`.

The extension multiplies the real test evaluated at the normalized real point
by a smooth cutoff in the logarithm of the real scale. The manifold smoothness
proof uses the similitude coordinate functions, the positivity of the real
scale, and the smoothness of the test after composition with normalized real
coordinates. The closures of the supports of the cutoff and the two factors
form a compact product in the split-centre chart. Finite bi-invariance follows
by transporting a common compact open subgroup for the weighted finite test.

A nonnegative smooth bump at zero has positive integral after transport to
the canonical positive torus. Dividing by that integral normalizes the
cutoff for the intrinsic positive Haar measure. Left translation along the
positive torus multiplies the real scale and preserves the normalized real
point and the finite component. Haar invariance therefore removes the
translated cutoff from the canonical average with coefficient one.

If the real test is centrally covariant, multiplication by a point of the
norm-one real centre preserves the scale and multiplies the normalized real
point by that central point. Thus the same extension is centrally covariant
under its adelic image with identity finite component, as recorded by
`exists_adelicTestFunction_canonicalNormOneAverage_covariance`.

The geometric context is Kottwitz, *On the λ-adic representations associated
to some simple Shimura varieties* (1992), §4. The test extension is a
consequence of the Library's split-centre and norm-one charts.
