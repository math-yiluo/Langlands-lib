# Compact covariant tests for section-valued convolution

For a continuous homomorphism \(i:M\to K\) of compact groups and a
continuous unitary action \(\sigma\) of \(M\) on a complex Hilbert space,
`compactCovariantAverage` takes the integral of
\(\sigma(m)v(k i(m))\) over a probability measure on \(M\).
Left invariance gives the right covariance of the averaged test.
The average is contractive in the supremum norm and preserves a common
bound on the pointwise differences. Right invariance of the measure on
\(K\), unitarity, covariance of the paired section, and Fubini's theorem
show that averaging preserves the compact integral pairing.

For a section \(u\) and vectors \(w,y\), `compactSectionKernelTest` at
\(k\) is \(\langle u(xk^{-1}),w\rangle y\) with basepoint \(x\).
A bound on the change of \(u\) under a fixed right translation gives a
bound for the corresponding difference of its averaged test from the
value at the identity. If \(u\) is covariant and \(\sigma\) is irreducible
and finite dimensional, the averaged test at the identity paired with
\(z\) gives \(\langle w,z\rangle\langle y,u(x)\rangle/\dim V\).
This formula uses right invariance of the measure on \(M\) and
`integral_inner_smul_inv_eq`. The Hermitian pairing is linear in its
second argument.

These are the compact pairing identities for the contracting-translate
argument of Bernstein–Krötz, [*Smooth Fréchet globalizations of
Harish-Chandra modules*](https://arxiv.org/abs/0812.1684), §12.1.4.
They express the identity term for a general compact unitary inducing
type by integrating the rank-one pairing along the inducing subgroup.
