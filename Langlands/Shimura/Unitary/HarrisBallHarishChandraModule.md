# The Harish-Chandra module of the norm-one polynomial action

Let \(F\) be a complex inner-product space, \(\tau\) a regular Levi action,
and \(W\) a section weight satisfying
`W.toFun z = τ.toFun (ballLeviTrivialization z)` for every affine coordinate
\(z\). For weighted polynomials \(v,w\) with \(\pi(g)v=w\),
`ballPolynomialLieAction_conj` gives
\(\pi(g)D(X)v=D(\operatorname{Ad}(g)X)w\).
Along a real tangent curve \(\gamma\) with tangent \(X\), this follows by
differentiating
\(\pi(g)\pi(\gamma(t))v=\pi(g\gamma(t)g^{-1})w\).
Conjugating the curve gives the tangent \(\operatorname{Ad}(g)X\).
The real form spans the complex Lie algebra, and both sides of the identity
are complex linear in \(X\).

For a nonzero finite-dimensional coefficient space with irreducible
stabilizer action, `ballUnitaryCompactFiniteLieAction` transfers
`ballPolynomialLieAction` across `ballUnitaryCompactFiniteEquiv`.
The transferred action gives the orbit derivative in the norm of the
polynomial closure. Compact elements preserve the compact-finite vectors,
so the conjugation identity gives the required compact covariance.
Together with continuity of the compact action, these are the hypotheses
of `HarishChandraPair.isGKModule_continuousFinite`. This proves `IsGKModule`
for `harrisUnitaryStabilizerPair` on the compact-finite vectors of the
closed weighted polynomial space.
