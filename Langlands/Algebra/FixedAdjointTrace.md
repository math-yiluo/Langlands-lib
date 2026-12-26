# Adjoint trace on a fixed Lie algebra

Let \(V\) be a finite-dimensional Lie algebra with central radical over a
field \(k\) of characteristic zero. Suppose that \(e\) is a Lie automorphism
of \(V\) and that a Lie homomorphism \(i:W\to V\) identifies a finite-dimensional
Lie algebra \(W\) with the fixed subalgebra of \(e\). Then `trace_fixed` gives

\[
 \operatorname{tr}(\operatorname{ad}_W w)
  =\operatorname{tr}(\operatorname{ad}_V(iw)) \qquad (w\in W).
\]

This identity is useful for the adjoint determinant of a twisted centralizer.
The proof below uses the Killing form on the ambient algebra. It allows an
automorphism of infinite order, including one with nontrivial Jordan blocks.

## A trace calculation

Suppose that a bilinear form \(B\) on a finite-dimensional vector space \(V\)
has left radical \(P\) contained in its right radical. Let \(T\) satisfy
\(B(Tu,v)=-B(u,Tv)\). Suppose further that \(T(P)\subset i(W)\subset P\)
for an injective linear map \(i\), and that \(Ti=iS\).

The induced form on \(V/P\) is left nondegenerate by construction, hence
nondegenerate. For such a form the isomorphism to the dual conjugates the
induced endomorphism to the negative of its transpose. Their traces agree,
so the trace on the quotient vanishes by characteristic zero. This is the
argument of `trace_zero` and `trace_quotient`. Symmetry of the form is
unnecessary.

By additivity of trace, only \(T|_P\) contributes to the trace on \(V\).
Write \(j:W\to P\) for \(i\) with restricted codomain and \(p:P\to W\)
for the map obtained by factoring \(T|_P\) through \(i\). Then \(T|_P=jp\)
and \(S=pj\), which have the same trace by cyclicity. This proves
`trace_subspace`.

## The form for an automorphism

Let \(K\) be the Killing form on \(V\), put \(x=iw\), and take

\[
 B(u,v)=K(eu-u,v),\qquad T=\operatorname{ad}_V x.
\]

If \(u\) belongs to the left radical of \(B\), then \(K(eu,z)=K(u,z)\)
for every \(z\). Symmetry of \(K\) and its invariance under \(e\) give
\(K(ev,u)=K(eu,ev)=K(u,v)=K(v,u)\). Thus \(u\) lies in the right
radical as well. Since \(ex=x\), the operator \(T\) commutes with \(e\).
Invariance of the Killing form under the Lie bracket makes \(T\) skew
for \(B\).

Every fixed vector belongs to the left radical \(P\). Conversely, for
\(u\in P\) we have \(eu-u\in Z(V)\) by `killingOrthogonal_top_eq_center`,
which uses the central radical hypothesis. Consequently
\(e[x,u]-[x,u]=[x,eu-u]=0\), so \(T(P)\) lies in the fixed subalgebra.
The bracket identity for \(i\) gives \(Ti=i\operatorname{ad}_W w\).
Applying `trace_subspace` proves the identity.
