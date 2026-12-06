# Characters of the determinant-one diagonal torus

The diagonal subgroup of a signature unitary group has one circle coordinate
per diagonal entry. In these coordinates the determinant is the product.
`signatureDetOneTorusEquiv` therefore identifies the determinant-one diagonal
torus with the kernel of the product map. The integral tuple \(m\) gives the
character \(\prod_j z_j^{m_j}\), defined by
`signatureDetOneTorusCharacter`. On a scalar \(z\) with \(z^n=1\), this
character takes the value \(z^{\sum_j m_j}\).

Two exponent tuples give the same character precisely when their difference
is constant. On the trace-zero diagonal with entries \(t\) and \(-t\) at
positions \(i\) and \(j\), their evaluations agree for every real \(t\).
The formula for the exponential implies that both tuples have the same
coordinate difference at \(i,j\). In the other direction, a common
translation multiplies the evaluation by a power of the determinant.

For the positive roots indexed by \(i<j\), the half-sum of roots has coordinate
\(\rho_j=(n-1)/2-j\), with indices starting at zero. The common term
\((n-1)/2\) drops out upon pairing any permutation of \(m+\rho\) with a
trace-zero diagonal. This gives the integer exponents
\(m_{w(j)}-w(j)\) in `signatureDetOneTorusCharacter_shifted_exp`.
For a dominant tuple \(m\), the sequence \(m_j-j\) is strictly decreasing.
Its permutations have the same sum, so two permutations that differ by a
constant agree. Hence `signatureDetOneTorusCharacter_shifted_injective`
distinguishes all the permuted parameters. Subtracting \(\rho\) from a
permuted parameter gives the exponents \(m_{w(j)}-w(j)+j\), whose sum is
\(\sum_j m_j\). The theorem `signatureDetOneTorusCharacter_shifted_scalar`
evaluates the resulting character on the scalar roots of unity.
