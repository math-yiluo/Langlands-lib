# Integral representatives from twisted fixed cosets

This is a descent step for the local counts in Halleck-Dubé, Lemmas
16.20 and 16.21 (pp. 158–160). It combines integral coset descent over the
inertia fixed field with the description of counts in `BaseCosetRepresentatives`.

Let \(M\) have a reductive model over the integers of \(F\). Write \(L\)
for the inertia fixed field, \(\iota\) for extension to \(L\), and
\(K,K_L\) for the corresponding integral subgroups. Given a rational Lie
vector \(x\) and any \(d\in M(L)\), set \(z=\operatorname{Ad}(d)x_L\)
and \(\delta_\sigma=d\sigma(d)^{-1}\) (`RationalLie.positionDefect`).
`RationalLie.fixedPositions` consists of those \(w\in M(L)\) for which
\[
 \operatorname{Ad}(w^{-1})z\in\mathfrak m(\mathcal O_L),\qquad
 w^{-1}\delta_\sigma\sigma(w)\in K_L
 \quad(\sigma\in\operatorname{Gal}(L/F)).
\]
The second condition fixes the coset \(wK_L\) under the twisted action.

`RationalLie.mem_fixedPositions_iff` identifies these elements precisely
as \(d\iota(g)k\) for \(k\in K_L\) and \(g\in M(F)\) satisfying
\(\operatorname{Ad}(g^{-1})x\in\mathfrak m(\mathcal O_F)\).
Indeed the second condition expresses Galois invariance of
\(d^{-1}wK_L\) under the ordinary action. Smoothness and connectedness
of the special fibre give descent of this coset. The first condition then
descends by integral invariance of the Lie lattice and reflection of
integrality under extension. The reverse inclusion uses Galois invariance
of the extended rational points and stability of \(K_L\).

For a homomorphism \(t\) of translations on the left, use
\(d\iota(t(\lambda))d^{-1}\) over \(L\) (`transportedTranslations`).
`CosetRepresentatives.descend` chooses rational representatives below a
given system upstairs. Coverage follows because \(\iota^{-1}(K_L)=K\),
and a collision downstairs would give a collision upstairs.

Apply this to the rational class endpoint `LocalLieFamily.baseEndpoint`
and the chosen valuation section of its stabilizer torus.
`mem_baseSupport_iff_fixedPositions` tests support by nonemptiness, and
`baseCosetCount_eq_card_fixedPositions` gives the extended cardinality of
any such system of representatives upstairs. These statements allow the
choice of \(d\) to be a diagonalizer. They do not assume or give a specific
parametrization of the fixed cosets.
