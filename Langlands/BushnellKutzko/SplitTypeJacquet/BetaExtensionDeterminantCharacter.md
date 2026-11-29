# Residue determinant twists of beta-extensions

The classification of beta-extensions in Bushnell and Kutzko (1993),
(5.2.2)(ii), supplies a character of \(J\) comparing two beta-extensions of
the same Heisenberg representation. The module uses a homomorphism satisfying
`IsSimpleJResidueDeterminant`. The proof identifies the comparison character
with a character composed with the residue determinant by checking on the
generators \(U(\mathfrak B)\) and \(J^1\). The right tensor unit realizes the
isomorphism as a scalar twist.

Conversely, any scalar twist through the residue determinant is smooth
and irreducible. Injectivity of the integral inclusion gives uniqueness of
the determinant lift. This verifies the character condition of (5.2.2)(ii)
and hence the beta-extension property.

`BetaExtensionDeterminantComparisonStatement` states these two operations for
matrix-coordinate strata and a supplied residue determinant. The carrier
universe is common to the two extensions. `betaExtensionDeterminantComparison_of`
uses the two directions of (5.2.2)(ii) to prove this proposition.
