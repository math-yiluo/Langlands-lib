# Paths in the signature unitary group

`exists_signatureUnitary_curve` joins the identity to any matrix preserving a
standard signature form \(J\). The curve is defined on \(\mathbb R\) and lies in
the signature unitary group for every parameter.

For a matrix unit \(u\) preserving \(J\), the positive definite matrix
\(p=u^*u\) satisfies \(JpJ=p^{-1}\). Put \(X=\log p\) by continuous functional
calculus. The ordinary adjoint fixes \(X\). Conjugation of the exponential
shows that \(\exp(JXJ)\) and \(\exp(-X)\) both invert \(p\). Applying the
self-adjoint logarithm to the equality of exponentials gives \(JXJ=-X\).
Consequently \(\exp(tX)\) preserves \(J\) for all real \(t\), and
\(k=u\exp(-X/2)\) is both ordinarily unitary and \(J\)-unitary. The two
unitarity equations imply \(kJ=Jk\).

The spectrum of \(k\) is finite and lies on the unit circle. The function
\(z\mapsto i\arg z\) is continuous on that finite set. Its functional calculus
gives a skew-adjoint \(Y\) with \(\exp Y=k\). It commutes with \(J\) because
both \(k\) and \(k^*\) do. The curve
\(\exp(tY)\exp(tX/2)\) preserves \(J\) and has values \(1\) and \(u\) at
\(t=0\) and \(t=1\). The proof gives the inverse of each exponential
explicitly and verifies continuity for the topology on matrix units.
