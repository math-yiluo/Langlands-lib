# Counting small values on dilates

`realPolynomialSublevel` proves `RealPolynomialSublevelStatement` of the
module `RealPolynomialSublevel`: a real version of the sublevel volume
bound of Lemma 7.1 in James Arthur, *The local behaviour of weighted
orbital integrals*, adapted to the logarithmic integrals of its Lemma 6.1.
The proof uses interpolation at the reference point and a finite sum of
translated dilation measures.

Fix \(x\in S\) and \(N\ge1\). For \(0\le i<N\) put
\(t_i=(N+i)/(2N)\). These numbers lie in \([1/2,1]\), and different nodes
are at least \(1/(2N)\) apart. In the Lagrange interpolation formula with
any \(d+1\) nodes, each basis polynomial at zero therefore has absolute
value at most \((2N)^d\). Indeed each numerator factor has absolute value
at most one and each denominator factor has absolute value at least
\(1/(2N)\).

Choose a continuous real linear functional of norm at most one with value
\(\|p(x)\|\) at \(p(x)\). Apply it to \(p(x+ty)\) with \(y\) fixed. This
gives a polynomial of degree at most \(d\) in \(t\). If \(d+1\) indices gave
\[
  (d+1)(2N)^d \|p(x+t_i y)\| < \|p(x)\|,
\]
interpolation at zero and the triangle inequality would give a value of
absolute value strictly below \(\|p(x)\|\), a contradiction.

Let \(B\) be the sublevel in \(K\) from the statement and
\(A_i=\{y:x+t_i y\in B\}\). Each \(A_i\) has measure at least \(\mu(B)\)
by translation invariance and the scaling law for additive Haar measure.
Each lies in the compact image \(L\) of \([1,2]\times K\times S\) under
\((r,z,x')\mapsto r(z-x')\). Integrating the indicator sum, which is bounded
by \(d\) on \(L\) and zero outside, gives
\(N\mu(B)\le\sum_i\mu(A_i)\le d\mu(L)\), as required.
