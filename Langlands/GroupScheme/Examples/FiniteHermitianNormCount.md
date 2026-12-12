# Norm-one vectors in finite Hermitian spaces

For a quadratic extension \(L/K\) of finite fields with \(|K|=q\), the
standard diagonal Hermitian norm is the sum of the coordinate norms from
\(L\) to \(K\). The number of vectors of norm one in dimension \(n+1\)
is \(q^n(q^{n+1}-(-1)^{n+1})\). These counts give the factors for
counting successive choices in a Hermitian orthonormal basis. The
corresponding finite unitary order is recorded in [Wall, equation
(2.6.1)](https://doi.org/10.1017/S1446788700027622).

`card_normFiber` uses surjectivity of the norm on the multiplicative
groups and the quotient of their orders \((q^2-1)/(q-1)\) to count the
nonzero fibers. Only zero has norm zero. To count the vectors, split off
the first coordinate. A tail of norm one forces that coordinate to be
zero, and each other tail permits \(q+1\) choices. This yields
\(N_{n+1}+qN_n=(q+1)q^{2n}\), where \(N_n\) is the count in dimension \(n\).
The closed formula follows from this recurrence and \(N_0=0\).
