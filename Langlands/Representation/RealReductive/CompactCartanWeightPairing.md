# The trace pairing and dominant translations on a compact Cartan

The negative trace form on a compact Cartan subalgebra is positive definite. The involution sends a Cartan vector \(X\) to \(-X\), so positivity of the involution gives \(-\operatorname{Tr}(L_{X^2})>0\) for \(X\ne 0\). `compactCartanCorootMap` uses this nondegenerate form to take the trace dual of the imaginary part of a parameter. The resulting vector satisfies the defining equations of `corootVector`.

`compactCartanWeightPairing` applies the negative trace form to the two trace-dual vectors. It is symmetric and agrees with `rootPairing`. A nonzero purely imaginary form has a nonzero trace-dual vector and hence positive squared norm.

The strict inequality in `compactCartanWeightPairing_self_lt_add_positiveRoots` is the norm calculation in Knapp, *Representation Theory of Semisimple Groups* (1986), proof of Proposition 10.44 (b), printed p. 380. If \(\lambda\) is dominant and \(\tau\) is a nonzero sum of positive roots with nonnegative coefficients, then \(\langle\lambda,\tau\rangle\ge 0\). The roots on a compact Cartan are purely imaginary, so \(\langle\tau,\tau\rangle>0\). Bilinearity gives \(\langle\lambda+\tau,\lambda+\tau\rangle>\langle\lambda,\lambda\rangle\).
