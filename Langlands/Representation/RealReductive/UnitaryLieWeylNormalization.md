# Weyl normalization of the unitary Lie algebra collision coefficient

`unitaryLiePositiveChamberTraceMass_eq_weyl` expresses the trace-one
coefficient of a sign-aligned chamber as
\[
  (-1)^q\,w(0)\,(D\Delta)(0)\prod_{i\in\iota} M_n.
\]
Here \(q\) is the number of opposite-sign collision pairs at zero,
\(w(0)\) is `weylRatio`, \(D\) is `collisionDerivative` at zero,
\(\Delta\) is `unitaryLieVandermonde`, and \(M_k\) is the trace-normalized
Haar mass of \(U(k)\). This is the identity-collision Weyl factor
in the orbital derivative limit.

For each factor let \(a=\min(n,p_i)\) and \(b=n-a\).
In positive rank all eigenvalues at zero belong to one cluster, whose
signature ranks are \(a\) and \(b\). Thus the local Weyl ratio is
\(a!b!/n!\) and the collision-pair count is \(ab\). At rank zero the
cluster set is empty and the corresponding product and sum are \(1\)
and \(0\).

Write \(F_k=\prod_{j<k} j!\). The volume formula gives
\(M_kF_k=(2\pi)^{k(k+1)/2}\) and yields
\[
 (2\pi)^{ab} M_a M_b(a! F_a)(b! F_b)
   = \frac{a!b!}{n!}\,(n!F_n) M_n.
\]
The Lean proof uses the splitting of the sum of the first \(n\)
positive integers to prove this identity. Multiplying it across the
factors and substituting the compact and full Vandermonde pairings
gives the coefficient formula with the Vandermonde phase and the
sign \((-1)^q\).

`measureReal_unitaryLieDefinite_univ` identifies the total Haar mass
of the definite product at positive trace scale \(c\) with
\(c\prod_{i\in\iota}M_n\). The pushforward of the product of the
trace-one definite factor measures has trace scale one by
`hasTraceDensity_unitaryLieFactorProductMeasure`. After scaling by \(c\),
uniqueness for exponential densities identifies this measure with the
given Haar measure. Its total mass follows from the mass formula for
a finite product of measures.
