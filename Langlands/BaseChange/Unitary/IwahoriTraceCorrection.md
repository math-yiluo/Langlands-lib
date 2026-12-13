# Integral trace correction

The norm criterion in `UnramifiedQuadraticNorm` gives a norm preimage \(y\) of
\(1+\pi\) for a fixed uniformizer \(\pi\). If every integral trace lay in the
maximal ideal, the identity for \((y-1)^2\) in
`exists_integral_trace_one` would put \(y-1\) in that ideal as well. Writing
\(y=1+\pi z\) would then give \(1=z+\overline z+\pi z\overline z\), with both
summands on the right in the maximal ideal. Hence some integral trace is a
unit, and dividing by that trace gives an integral parameter \(\eta\) of
trace one.

The affine endpoint calculation uses `exists_skew_close`. If
\(b+\overline b\) has order at least two, subtracting
\(\eta(b+\overline b)\) gives a skew parameter congruent to \(b\) modulo
the square of the maximal ideal. In `lower_endpoint_trace_le`, the first and
last terms in the endpoint entry of \(A^{-1}A\) give \(b+\overline b\).
Every interior term is a product of two strict lower entries and has order
at least two.
