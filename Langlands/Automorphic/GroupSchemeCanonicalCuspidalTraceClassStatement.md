# Cuspidal trace class for tests on the canonical quotient group

`Langlands.Global.RestrictionSplitCentre.GroupSchemeCanonicalCuspidalTraceClassStatement`
is the trace-class assertion of Getz–Hahn Theorem 9.1.2 for the canonical
split-centre quotient over a number field. For a connected reductive affine
group scheme \(G\) over \(F\), the Hilbert space is the closed almost-everywhere
cuspidal subspace of \(L^2([G])\), where
\([G]=A_GG(F)\backslash G(\mathbb A_F)\). The construction takes the
parabolic structure input `ParabolicDynamicStatement`; the Library supplies
it as `Langlands.GroupScheme.parabolicDynamic`.
[Canonical cuspidal subspace](GroupSchemeRestrictionCanonicalCuspidalL2.md)

The test variable is a compactly supported continuous function on the norm-one
group \(G(\mathbb A_F)^1\), which is the group \(A_G\backslash G(\mathbb A_F)\)
in the positive-centre decomposition. The split torus presentation determines
the norm-one projection used to pull the function back to \(G(\mathbb A_F)\).
The pullback has smooth archimedean slices and left and right open finite levels
as in `IsPositiveQuotientTestFunction`. A split presentation exists by
`isSplitComponent_canonicalComponent`, and the assertion holds for every
presentation. With the embedded norm-one Lie atlas, the theorem
`groupSchemePositiveQuotientTestTensor` identifies the test condition with
the algebraic tensor of smooth compactly supported infinite-place functions
and Schwartz–Bruhat finite-adelic functions.
[Quotient test functions](GroupSchemePositiveQuotientTestLiftStatement.md),
[tensor comparison](GroupSchemePositiveQuotientTestTensorProof.md),
[norm-one projection and quotient](../Global/AdelicSplitCenterQuotient.md)

`canonicalNormOneCuspidalIntegratedAction` integrates the restriction of the
canonical cuspidal right action to \(G(\mathbb A_F)^1\) against the test, with
the Library's fixed Haar measure there. Its value on a vector is its weighted
Bochner orbit integral. A compactly supported continuous test is automatically
Haar integrable. The conclusion is `OperatorIdeals.IsTraceClass` for this
bounded operator on the cuspidal subspace. The operator uses the canonical
measure on \([G]\) and is specified independently of the split presentation.
[Canonical right action](GroupSchemeCanonicalCuspidalIsotypicDecompositionStatement.md),
[operator ideals](../Analysis/OperatorIdeals.md)

Getz–Hahn use the split-centre decomposition in §2.6, (2.19)–(2.22) and
Lemma 2.6.2, printed pp. 68–69 (PDF pp. 85–86). Equation (9.2), printed
p. 239 (PDF p. 251), defines the integrated operator, and printed p. 240
(PDF p. 252) specifies its test space. Theorem 9.1.2, printed p. 241
(PDF p. 253), asserts trace class on \(L^2_{\mathrm{cusp}}([G])\).
The statement here expresses the test group through the norm-one
identification and uses the separately proved closedness of the cuspidal
subspace. Registered source `getz-hahn-2024-automorphic-representations`,
SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
