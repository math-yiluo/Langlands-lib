# Local stability under small scalar shifts

`kpTraceShift x y c` means that the underlying matrix of `y` is that of `x` plus `c` times the identity. Reversing this relation negates the shift, and simultaneous conjugation preserves it.

For a locally constant compactly supported test on the general linear group over a characteristic-zero nonarchimedean local field, `kpTraceShift_stable` proves uniform stability on scalar multiples of conjugates. The initial and shifted matrices lie in a fixed compact set. If either test value is nonzero, the scalar belongs to `kpTraceScalarBound` for that set and the support. A tube argument on the product of this compact scalar bound and the support supplies one neighborhood of zero in which all shifts preserve the test values. The proof uses the open embedding of the general linear group into matrices and applies the same argument to the reverse shift.

`exists_kpTraceShift` takes a regular elliptic matrix and any neighborhood of it. The cofinite irreducibility result for shifted powers from `KPEllipticPowerFibre` yields a sufficiently small shift into that neighborhood with regular elliptic power. Uniform stability implies equality of the two linear central averages at every corresponding conjugate.
