# Exponential tests with fixed support

Let \(\chi\) be a smooth complex test supported in a fixed compact set
\(K\) of a real normed vector space, and let \(a\) be a smooth
complex-valued amplitude. The test `fixedSupportExponentialTest` evaluates
at \(x\) as
\[
 a(x)^j e^{z a(x)}\chi(x),\qquad z\in\mathbb C.
\]

In finite dimension, the pairing of this test with a continuous
complex-linear functional on the fixed-support test space is entire.
The real derivative given by `FixedSupportTestSmoothness` is complex-linear
because the directional derivative of \(e^{z a(x)}\) in direction \(v\) is
\(v a(x)e^{z a(x)}\). Thus the complex derivative of the pairing is the
pairing with the power raised from \(j\) to \(j+1\).

For \(a(x)=\xi(x)\) with \(\xi\) a real covector, the derivatives of the
pairing for \(j=0\) at \(z=0\) are the moments of \(\xi(x)^j\chi(x)\).
If all positive-order moments vanish, subtracting the zeroth moment gives
an entire function with every derivative zero at the origin. The analytic
identity theorem makes that function zero. Evaluating at \(z=i\) gives
`fixedSupportPlaneWave_pairing_eq_of_moments`.
