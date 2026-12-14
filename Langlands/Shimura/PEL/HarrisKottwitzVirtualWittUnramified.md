# The unramified coefficient field in rational Witt vectors

`VirtualWitt.unramified U k` gives a periodic embedding for the actual
`FrobeniusExtension U` of degree `r`, for an algebraically closed perfect
residue field `k` of characteristic `p`. In particular the Frobenius action
on the coefficient field agrees with the action specified by `U`.

The local degree formula and ramification index one give residue cardinality
`p ^ r`. Put `m = p ^ r - 1`. A generator of the multiplicative group of the
residue field is a simple root of `X^m - 1` since `p` does not divide `m`.
Hensel lifting gives an `m`-th root in the integer ring which is primitive by
reduction. Its image in the algebraic closure has norm one. The inverse of the
chosen geometric Frobenius acts on its residue by the `p`-th power, by
`KottwitzDual.residue_integerAut_inv_pow`. The two lifts agree because
`m` is a unit in the closure integers. Injectivity of `U.embedding` now
identifies the arithmetic action on the primitive root.

Restrict the first `r` powers of arithmetic Frobenius to the algebra generated
by this root. They are distinct since the exponents `p^i - 1` for `0 ≤ i < r`
are distinct and lie in `[0,m)`. Subtracting one from each exponent also
handles `p = 2` and `r = 1`. The algebra therefore has dimension at least
`r` and is the whole field. This gives `unramifiedGenerator`, to which
`ofRootGenerator` applies.
