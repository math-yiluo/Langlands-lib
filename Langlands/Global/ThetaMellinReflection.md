# Mellin reflection with theta zero terms

`thetaMellinReflection` proves `ThetaMellinReflectionStatement`. Let `t` be the logarithm
of a positive radial coordinate. The two theta functions have absolute exponential
moments of every real order on `t > 0`. Their relation is

`θ(t) + k = exp(−n t) (θ′(−t) + k′)`.

The proof writes each original Mellin integral as the sum of its integrals on `t > 0`
and `t ≤ 0`. The first is entire by differentiation under the integral with exponential
moments. For the second, the theta identity gives the dual positive-ray integral at
`n − s` after `t ↦ −t`, together with two elementary integrals. On `Re(s) > n` they
converge absolutely and contribute `k′/(s − n) − k/s`. The resulting formula gives a
meromorphic continuation. Applying the same argument to the reflected identity gives
the dual continuation, and substitution of `n − s` exchanges the two formulas.

This is the radial calculation in Weil, *Basic Number Theory*, 2nd ed. (1973),
Chapter XI, §2, proof of Proposition 2, printed pp. 205–206, following the splitting
of the Mellin integral in Chapter VII, §5. In that application the constants are
Fourier zero terms multiplied by the integral of a weight on the compact norm-one
quotient. The two constants can be zero or nonzero in the stated calculation.
