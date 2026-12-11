# Finite generation over the central split symbols

Module `Langlands.Representation.RealReductive.ChamberCentralSymbols`.

For a minimal parabolic pair, `chamberIntegralDirection` is the split vector
with central coordinate zero and all simple-root values equal to one. Every
restricted root takes an integer value on this vector. The complexified
restricted-root spaces therefore supply the spanning integral eigenspaces
required by `chamberGradingData`.

The zero-weight Lie algebra for this direction centralizes the split
subspace. Consequently the trace projection kills the nonzero
grading-weight vectors, as each is a nonzero scalar multiple of its bracket
with the grading's regular Cartan element. The split polynomial substitution
thus factors through the restriction to zero-weight variables.
`chamberCartanSubstitution` is surjective because the linear symbols of the
split basis vectors are the split polynomial variables.

The homogeneous polynomials `chamberCentralLeadForm` are the images of the
Cartan leading forms under this substitution.
`radialPrincipalSymbol_leadElement` identifies them with the split symbols of
the corresponding central enveloping elements.
`moduleFinite_chamberCentralLeadForm` descends finite generation from the
Cartan polynomial ring along the surjective substitution.

This is the finite-generation argument of Casselman and Miličić,
*Asymptotic behavior of matrix coefficients of admissible representations*,
§1, Corollary 1.3, p. 876, expressed using the explicit Cartan leading forms
in `ParabolicCenterProjectionFiniteProof`.
