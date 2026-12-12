# The support condition at good regular elements

`KPGoodRegularSupportStatement` isolates the group-theoretic implication
used to determine a genuine character from its values at star elements.
Take a characteristic-zero nonarchimedean local field `F` containing a primitive
`n`-th root of unity, with `n` and `r` positive. The cover of `GL_r(F)` has the
same algebraic data as in [star character determination](KPStarCharacterDeterminationStatement.md).
The pairing `H` is the Hilbert symbol or its inverse, the Steinberg kernel is
assumed central, its character takes every coroot defect to `H⁻¹`, and the
factor set has determinant twist `c : ℤ`.

Write `p` for the projection. Suppose `p γ` is regular semisimple and every
lift of an element commuting with `p γ` commutes with `γ` (the predicate
[`IsGoodCoverElement`](KPKazhdanDensityStatement.md)). Then there are a central
cover element `z` and a matrix `x` in `GL_r(F)` such that
\(p(γ)=p(z)x^n\) and \(x^n\) is regular semisimple. No splitting data or
representation is required.

This is the necessity part of the proposition in §3 of Y. Z. Flicker and
D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64 (1986),
printed pp. 59–60 (PDF pp. 7–8), `flicker-kazhdan-1986-metaplectic-correspondence`,
SHA-256 `483c6fb2042bf9bb85348d7442a70ec99ab7d1e197a63b500a599785179c3144`.
The paper's `m` is the twist parameter `c`. Its condition of trivial
commutators is independent of the lifts. Its conclusion uses a power in
the centralizer torus and a scalar in the projected center. The displayed
form follows because multiplication by an invertible scalar preserves
distinct eigenvalues. Inverting the symbol inverts the commutators and
preserves their triviality. The converse is outside this statement.
