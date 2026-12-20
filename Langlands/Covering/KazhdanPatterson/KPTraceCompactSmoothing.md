# Smoothing from a finite family of translates

`KPTraceCompactSymmetry` gives a function criterion for the operator argument
of `KPTraceFiniteTypeCompression`. It generalizes the anti-involution argument
of `KPTraceSphericalSmoothing` to functions whose translates under a subgroup
can be expanded using a finite subgroup. The motivating subgroup is compact,
although compactness itself is unnecessary.

Let \(D\le K\le G\) with \(D\) finite, and let \(P\) be a subgroup of \(G\).
Every \(g\) must admit a decomposition \(kal\) with \(k,l\in K\) and
\(a\in A\subset P\) commuting with \(D\), with \(kl\in P\) if \(g\in P\).
A homeomorphic anti-involution \(\tau\) fixes \(A\) pointwise and inverts
\(K\). The function \(f\) is invariant under \(\tau\) and conjugation by
\(K\), and vanishes outside \(P\). For each \(k\in K\) we require
\[
 f(k^{-1}x)=\sum_{d\in D} t_d f(d^{-1}x).
\]
If \(k\in P\), the coefficients must vanish unless \(d^{-1}\) is conjugate
to \(d\) in \(D\).

`KPTraceCompactSymmetry.smoothing` proves `KPTraceSmoothing` for such an
integrable function on a second countable locally compact topological group
with a two-sided Haar measure. In an irreducible unitary representation
\(\pi\), let \(T\) be the integrated operator. The translation formula also
holds with \(k,d\) replaced by their inverses and the same coefficients,
by applying \(\tau\) and using conjugation invariance. Integration gives
both expansions for \(\pi(k)T\) and \(\pi(k^{-1})T\). Also \(T\) commutes
with \(\pi(K)\).

Write \(\Phi\) for summation over conjugations by \(\pi(D)\). For \(g=kal\)
in \(P\), compressing between two copies of \(T\) reduces the action to
\(\pi(kl)T\pi(a)T\), and for \(\tau g\) the same formula uses \((kl)^{-1}\).
The expansions give the same result after applying \(\Phi\), because
\(T\pi(a)T\) commutes with \(\pi(D)\) and conjugate terms have equal sums.
Now expand the middle \(T\) in \(\Phi(T\pi(a)T\pi(b)T)\) as an integral.
The change of variables by \(\tau\) reverses \(a,b\) by the preceding
identity on \(P\). Since \(\Phi\) multiplies both triple products by
\(|D|\), this proves the reversal identity needed for
`KPTraceFiniteType.traceClass`.
