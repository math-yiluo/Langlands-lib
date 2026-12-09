# Polynomial growth of unitary matrix balls

`exists_measure_matrixBall_le_polynomial` uses a closed multiplicative
embedding into a finite-dimensional real normed algebra and a bound on
the norm of the inverse by a constant times the original norm. The
group has measurable multiplication and the left-invariant measure
is finite on compact sets. Divide
the coordinates of the radius-\(R\) matrix ball into intervals of
length proportional to \(R^{-1}\). If two group elements give the same
grid cell, the norm bound on inversion puts their left difference in
one fixed compact neighborhood of the identity. Choosing one group element
in each occupied cell covers the matrix ball by a finite union of left
translates of that neighborhood. Its measure is finite by compact
finiteness. Left invariance and the grid count give a single finite
coefficient for a bound of order \(R^{2d}\) for \(R\geq 1\), where \(d\)
is the real dimension of the ambient algebra.

`exists_measure_unitaryMatrixBall_le_polynomial` applies this bound to
Haar measure on every closed subgroup of the product unitary group
with its induced Borel structure. The signature
adjoint is a continuous real-linear map on the matrix algebra, and it
agrees with inversion on the unitary matrices. This gives the required
inverse norm bound for the subgroup.
