# The geometric orbit of a central shift

Waldspurger, *A propos du lemme fondamental pondéré tordu*, §§5.3–5.4,
pp. 151–152, uses the barred class and the ambient central term to form
the shifted Lie elements at the different twists. The sets of rational
representatives there may be empty. `DiagramShiftStabilityStatement`
describes the geometric orbit before taking any rational locus.

Use the [shift data](DiagramLeviShift.md) with covering map
\(D.f:p\to n\). Let \(K\) be an algebraic closure of the characteristic
zero field \(F\). Fix a homomorphism \(f:n\to M\) over \(F\) and write
\(N=f(n(K))\). Suppose the comparison of the barred torus with the
torus of \(n\) is realized in \(M\) up to conjugation by \(N\), in the
sense of [torus transport](DiagramToralTransport.md) at the identity.

Let \(U\) be the nonempty stable class of the barred endoscopic point
with coordinates \((u,v)\). Suppose the full barred ambient point at
\((u,v,w)\) is regular, and let \(Z\) be the rational transport to \(n\)
of the central parameter with coordinate \(w\).
`DiagramShiftData.geometricOrbit` uses every toral representative of
a member of \(U\). It takes its image \(X\) in the geometric Lie algebra
of \(p\) via the character pullback of the inner datum, forms
\[
   d(D.f)(X) + Z_K,
\]
and maps all its \(n(K)\)-conjugates to the Lie algebra of \(M\) by
\(df\).

The statement identifies this set with \(N\cdot Z_0\) for any image
\(Z_0\) of the full barred toral point. It also asserts that for every
\(\sigma\in\operatorname{Aut}(K/F)\) one has
\(\sigma Z_0\in N\cdot Z_0\). Indeed the barred class has a single
Galois-stable Weyl orbit, and pullback takes it to a single Galois-stable
Weyl orbit on the covering torus. The covering map is rational and the
added vector is rational and central. The torus comparison then gives
the stated orbit, independently of any rational realization on \(p\).
