# Normalized central polynomial peaks on the unitary group

For positive rank and a positive integer \(t\), `unitaryNormalizedPeaks`
gives a nonnegative real-valued kernel \(w\) in the complex continuous
degree space of order \(t^4\). It has Haar mass one and row-sum first
moment at most \(C/t\). Left convolution by this kernel equals the right
average \(u\mapsto \int w(k)u(\,\cdot\,k)\,dk\).

The initial peak is affine in the real trace, so it has degree one in
entries and conjugate entries. Its normalized power has the claimed
degree. The real trace is invariant under conjugation and inversion of
a unitary matrix, which identifies left convolution with the right
average. Entrywise bounds by Frobenius distance and the first moment
estimate of `UnitaryPolynomialPeakMoment` give the row-sum bound.

The theorem `norm_leftConvolution_sub_le_of_shift` applies to a normalized
kernel with this right average formula. If the differences \(u(xk)-u(x)\)
have norm at most \(L\|k-1\|\) uniformly in \(x,k\), the convolution error
is bounded by \(L\) times the kernel's row-sum first moment.
