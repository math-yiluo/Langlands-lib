# Smooth adjoint tests for the Hom Casimir

Let \(V\) be the smooth vectors of a Hilbert representation \(\pi\), with
inclusion \(\iota\) in the Hilbert space. For a complex vector space \(E\),
`smoothAdjointTests` consists of the endomorphisms \(T\) of
\(\operatorname{Hom}(E,V)\) such that for each \(\varphi\in E^*\), \(e\in E\)
and \(y\in V\) there exists \(z\in V\) with
\[
  \langle\iota y,\iota(T(\varphi\otimes x)(e))\rangle
  =\langle\iota z,\iota x\rangle \quad(x\in V).
\]
Here \(\varphi\otimes x\) maps \(a\) to \(\varphi(a)x\). This condition
expresses continuity of these scalar tests in the Hilbert norm of \(x\)
with a smooth representing vector.

The identity has this property. For unitary \(\pi\), differentiating the
constant inner product along the exponential curve gives skew symmetry of
the smooth operator. Right composition by `smoothHomDerivative` preserves
the property because on rank-one maps the derivative gives
\(\varphi\otimes d\pi(X)x-(\varphi\circ d(X))\otimes x\). The first term
uses skew symmetry and the second uses the test for a new functional.
Closure under sums and scalars now gives `aeval_mem_smoothAdjointTests`
by induction on powers of `smoothHomCasimir` and then on polynomials.

`eq_zero_of_smoothAdjointTests` assumes irreducibility of \(\pi\), finite
dimension of \(E\), equivariance for the Hom action and vanishing of \(T\)
on all rank-one maps into a fixed nonzero smooth line. Equivariance
transports vanishing to every translate of the line, since the action on
\(E\) is invertible. The translates span a Hilbert-dense subspace by
`FormalAdjointCommutant.dense_of_invariant`. Thus each represented scalar
test vanishes everywhere. Testing against the output vector itself gives
vanishing on all rank-one maps. Expanding in a basis of \(E\) yields \(T=0\).
This derives the extension step for polynomial identities from the smooth
action and Hilbert irreducibility alone.
