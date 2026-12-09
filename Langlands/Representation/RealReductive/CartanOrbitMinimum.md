# The norm minimum on a closed adjoint orbit

`lieAlgebraTraceQuadratic` evaluates the positive involution trace form
on the diagonal. The associated real inner product defines a norm whose
topology is the given finite-dimensional Lie algebra topology. A
nonempty closed adjoint orbit contains an element minimizing this norm.

At an orbit minimum \(X\), differentiate the quadratic form along
\(\operatorname{Ad}(\exp(tZ))X\). The derivative is twice the trace
pairing of \([Z,X]\) with \(X\). The adjoint of the commutator action of
\(X\) for the trace form is the commutator action of \(X^\dagger\).
Hence the derivative vanishes in every direction exactly when
\([X,X^\dagger]=0\). The proof takes \(Z=[X,X^\dagger]\) and applies
positivity. This supplies a representative adapted to the Cartan
involution for the conjugacy in Wallach, *Real Reductive Groups I*
(1988), §2.3, pp. 56–57.

The centralizer of such an \(X\) is stable under the involution.
If \([X,Y]=0\), the Jacobi identity gives \([X,[X^\dagger,Y]]=0\).
Pairing this identity with \(Y\) and moving the commutator across the
trace form gives zero squared norm for \([X^\dagger,Y]\). Applying the
involution now gives \([X,Y^\dagger]=0\).
