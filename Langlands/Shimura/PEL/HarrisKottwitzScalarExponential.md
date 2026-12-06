# Scalar and traceless parts of the Harris exponential

For a direction \(Y\) in the real form `harrisUnitaryRealForm n I d`, let \(w_i=\operatorname{tr}(Y_i)/n\).
The adjoint conjugates trace and sends \(Y_i\) to \(-Y_i\), so \(w_i\) is
purely imaginary. Consequently \(X_i=Y_i-w_i1\) is still skew-adjoint,
and is traceless by the trace projection formula.

The curve `harrisTraceCircleCurve` has coordinate
\(\exp(tw_i)\) on the scalar circle. Under the scalar cover the pair
of this curve and the determinant-one exponential of \(X\) is the
exponential curve `harrisUnitaryExpCurve` of \(Y\) in
`HarrisUnitaryGroup n I d`, the multiplier-one group in signature
coordinates, for every real \(t\). The scalar matrix \(w_i1\) commutes
with \(X_i\), and the algebra map carries the scalar exponential to
the matrix exponential.

Let the place set be finite and fix integer exponents \(k_i\). The
function \(t\mapsto\prod_i c_i(t)^{k_i}\), where \(c_i(t)\) is the
coordinate of the trace circle curve at \(i\), has derivative
\(\sum_i k_i w_i\) at \(t=0\)
(`hasDerivAt_harrisTraceCircleCurve_power`). The proof rewrites the
product of the powers as \(\exp(t\sum_i k_i w_i)\). At a general point
\(t\) the derivative is \(\bigl(\sum_i k_i w_i\bigr)\exp(t\sum_i k_i w_i)\).
At \(t=0\) the exponential factor is \(1\), giving the displayed derivative.

Let a bounded action have the scalar circles acting through a homomorphism
\(c\) to \(\mathbb C\), and fix a vector \(x\). Assume two derivatives at
\(t=0\): the function \(t\mapsto c(\text{trace circle curve at } t)\) has
derivative \(a\), and the orbit of \(x\) under the restricted action along
the determinant-one exponential of the traceless projection has derivative
\(x'\). Then the orbit of \(x\) along the Harris exponential of \(Y\) has
derivative \(x'+a\,x\) at \(t=0\)
(`hasDerivAt_harrisUnitaryExpCurve_of_cover`). By the curve identity this
orbit is the scalar \(c(\cdot)\) times the restricted orbit for every
\(t\). The product rule for scalar multiplication applies at \(t=0\),
where both curves pass through the identity, so the character has value
\(1\) and the restricted orbit has value \(x\).
