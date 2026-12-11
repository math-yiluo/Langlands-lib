# Real cotangent normalization under an additional integral

`KPRealCotangentJetIntegralStatement` evaluates the normalized cotangent
operator on a nested jet whose angular values are given by an integral over
an additional measure space. In odd parity the two angular endpoint values
of each section of the integrand sum to zero. The statement assumes the
endpoint sections are integrable in that case, and the weighted kernel is
jointly integrable on the product of the cotangent coordinate and the
additional measure space.

The proof uses the operator from `kpRealCotangentJetNormalization`. Integration
preserves the endpoint cancellation, so its evaluation formula applies to
the nested jet. The scalar Mellin weight is moved into the additional
integral, and Fubini gives the integral of the individual normalized
cotangent values. Differentiability as a family of continuous linear maps
is inherited from the cotangent operator.
