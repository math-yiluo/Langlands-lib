# Scalar and traceless parts of the Harris exponential

For a real matrix direction \(Y\), let \(w_i=\operatorname{tr}(Y_i)/n\).
The adjoint conjugates trace and sends \(Y_i\) to \(-Y_i\), so \(w_i\) is
purely imaginary. Consequently \(X_i=Y_i-w_i1\) is still skew-adjoint,
and is traceless by the trace projection formula.

The curve `harrisTraceCircleCurve` has coordinate
\(\exp(tw_i)\) on the scalar circle. Under the scalar cover the pair
of this curve and the determinant-one exponential of \(X\) is the
Harris exponential of \(Y\). The scalar matrix \(w_i1\) commutes
with \(X_i\), and the algebra map carries the scalar exponential to
the matrix exponential.

On the trace circle curve, the scalar character with exponents \(k_i\)
has derivative \(\sum_i k_i w_i\). The proof rewrites the product
of the powers as the exponential of \(t\sum_i k_i w_i\).
For a bounded action on which the scalar circles act by a character,
the orbit derivative of the Harris exponential is the determinant-one
orbit derivative plus the scalar derivative acting on the vector.
This follows from the curve identity and the product rule for scalar
multiplication.
