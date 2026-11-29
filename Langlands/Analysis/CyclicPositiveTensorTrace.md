# Trace of a positive tensor with a cyclic permutation

Apply one linear operator in every tensor position and compose with the cyclic
permutation of the positions. In an eigenbasis, the only tensor basis vectors
that contribute to the trace have the same basis index in every position. Their
contributions are the eigenvalues raised to the length of the cycle.

`CyclicPositiveTensorTraceStatement` applies the computation to a nonzero
positive operator on a finite-dimensional complex inner product space. Its
orthonormal eigenbasis has nonnegative real eigenvalues, and at least one is
positive. Therefore the cyclic tensor trace has strictly positive real part.
