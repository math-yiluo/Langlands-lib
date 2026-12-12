# A complex test for the two real signatures

`Langlands.RealReductive.Bridge.ClozelComplexTestStatement n` isolates the
complex test needed by both `CompactPlacePair` and `NoncompactPlacePair`.
Take `1 ≤ n`, `p ≤ n` equal to `n` or `n - 1`, the involution given by the
signature matrix, a strictly decreasing integral weight `κ` and a unitary-group
representation `ξK` whose differential is finite dimensional, irreducible and
of highest weight `κ`. For each complex-group Haar measure there must be a
single smooth compactly supported bi-`U(n)`-finite `φ` on `GL_n(ℂ)` with
`HasTwistedTracesOfWeight` for `baseChangeWeight κ`. This tests every unitary
irreducible and every nonzero bounded intertwiner, with nonzero trace exactly
at the specified infinitesimal character.

For **every** unitary-group Haar measure and continuous compactly supported
`fEP` with the following two properties at regular elements, the same `φ`
must work. The orbital integral vanishes off the elliptic set. On the elliptic
set its product with the centralizer mass equals `tr ξK(γ)`. Both requirements
range over every density and corresponding system of orbit measures. Then
`φ` has `HasEllipticTwistedOrbitalIntegrals` and is associated with
`(-1)^(p(n-p)) / binom(n,p)` times `fEP`. This quantifier order allows the
unitary function to be specified separately, including the prescribed
normalized character for `p = n`.

This is a derived formulation of the matching in Clozel (1991), (3.19) and
Corollary 3.11 on printed p. 118 and (4.15) on pp. 125–126. `IsAssociated`
includes convergence and individual twisted vanishing for regular norms
outside the unitary group up to conjugacy. The normalization follows
`UnitaryEulerPoincareAssociationStatement`, which uses the regular orbital
formulas and the two stable class counts. Compare Clozel–Labesse (1999),
Appendix A, printed pp. 120–123, Théorème A.1.1 and Corollaire A.1.2 with
its remark, for the trivial-coefficient formulas and the unitary count.
