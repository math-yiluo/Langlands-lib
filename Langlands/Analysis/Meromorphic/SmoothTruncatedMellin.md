# Derivative bounds for a truncated Mellin numerator

For an amplitude of class `C^(n+1)` on `[0, 1]`, use its Taylor coefficients at
zero through order `n`. Taylor's remainder theorem bounds the subtracted
amplitude by `B t^(n+1)` if the derivatives through order `n+1` are bounded by
`B`. The absolute value of the Mellin integrand for this remainder is bounded
by `B t^(Re(s)+n)`, whose integral on `(0, 1]` is `B / (Re(s)+n+1)`.

The resulting numerator is holomorphic on `Re(s) > -n-1`. For an amplitude
with values in a complex Banach space, it equals the original Mellin
integral times the pole factors on `Re(s) > 0`.
The numerator is bounded on each compact subset of the larger half-plane by a
constant times the common derivative bound. The proof estimates the finite
Taylor contribution term by term and uses compactness to bound the continuous
factors in the estimate. The constant depends only on the compact set and the
Taylor order.
