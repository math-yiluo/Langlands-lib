# Cutoff transform on the positive dual cone

Let \(T\) be the collision distribution in an ordered chamber meeting
`unitaryLiePositiveAngles`. For a positive covector \(\ell\) and a scalar
test \(\phi\), `unitaryLieChamberCutoffTransform` pairs \(T\) with a smooth
compactly supported test that agrees with \(\phi(\ell(X))\) on the positive
semidefinite cone. The difference of any two such tests vanishes on the
cone, so the support theorem for \(T\) gives the same pairing.

The local lower bound \(k(X)\ge\varepsilon\|X\|\) holds for each \(k\)
in an open neighborhood of \(\ell\) and each \(X\) in the cone. If the
scalar support lies in the ball of radius \(R\), then \(k(X)\) in that
support implies \(\|X\|\le R/\varepsilon\). A smooth bump equal to one on
this ball and supported in a larger compact ball gives a family of
representatives with a common support. The family depends continuously
on \(k\) in the fixed-support test topology, so its pairing with \(T\)
is continuous on the positive dual cone.

Along the line \(k=\ell+tm\), the same cutoff works for the derivative
with respect to \(t\), since the topological support of \(\phi'\) lies
in that of \(\phi\). `hasDerivAt_unitaryLieChamberCutoffTransform` uses
the fixed-support differentiation theorem to identify the derivative
at \(t=0\) as the pairing with a test agreeing with
\(m(X)\phi'(\ell(X))\) on the cone. This construction uses the cone
support and local norm bound of the collision distribution.
