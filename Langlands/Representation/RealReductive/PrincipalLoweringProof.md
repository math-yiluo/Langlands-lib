# Injectivity of principal lowering in positive degree

`principalLowering` proves `PrincipalLowering`. Let \(P\) be minimal and
let \(D\) be orthogonal to the central split directions with
\(\alpha(D)=1\) for every simple restricted root. Choose a nonzero
\(X_\alpha\) in each such root space and set
\(F=\sum_\alpha X_\alpha^\dagger\). The proof uses the commutator
relations of raising and lowering operators in the ambient real algebra.

## Constructing a raising operator

Let \(W\) be the subspace of split elements of the form \([E,F]\) with
\([D,E]=E\). For distinct simple roots \(\alpha,\beta\), the difference
\(\alpha-\beta\) cannot be a root. Either sign would express one simple
root as a sum of two positive roots. Thus `simple_cross_zero` gives
\([X_\alpha,X_\beta^\dagger]=0\). Minimality ensures that
\(A_\alpha=[X_\alpha,X_\alpha^\dagger]\) belongs to the split part,
and now \(A_\alpha=[X_\alpha,F]\) belongs to \(W\).

For the split trace form \(B\), `traceForm_commutator_dagger` gives
\[
 B(A_\alpha,H)=\alpha(H)\operatorname{tr}(X_\alpha^\dagger X_\alpha)
\]
with the trace taken in the regular representation. The trace factor
is positive. Consequently every \(H\in W^\perp\) is killed by every
simple root and so is central in the split part. The hypothesis on \(D\)
puts it in \(W^{\perp\perp}=W\), since the split trace form is symmetric
and positive definite. This proves `exists_raising`.

## The commutator argument

Write \(d,e,f\) for the commutator actions of \(D,E,F\) on the ambient
algebra. They satisfy \(de-ed=e\) and \(ef-fe=d\). Suppose \(Y\ne0\),
\(dY=tY\) with \(t>0\), and \(fY=0\). Starting with \(Z=Y\) and \(r=0\),
`lower_kernel_zero` inductively constructs nonzero \(Z\) satisfying
\[
 dZ=(t+n)Z,\qquad efZ=-rZ,\qquad r\ge0.
\]
Indeed \(feZ=-(r+t+n)Z\), so \(eZ\ne0\). Applying \(e\) to this
identity gives the second relation at the next step with \(r+t+n\)
in place of \(r\). The first commutator relation raises the weight by
one. This makes every \(t+n\) an eigenvalue of \(d\), contradicting
finiteness of its spectrum in finite dimension.
