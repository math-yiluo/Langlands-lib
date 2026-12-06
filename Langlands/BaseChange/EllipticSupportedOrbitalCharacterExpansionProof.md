# Elliptic character expansion of elliptically supported test functions

`Langlands.BaseChange.ellipticSupportedOrbitalCharacterExpansion` proves
`Langlands.BaseChange.EllipticSupportedOrbitalCharacterExpansionStatement.{u, uV}`.
For a test function supported in the regular elliptic set of `GL_n(F)`, its weighted
orbital integral on that set is a finite linear combination of conjugated characters
of irreducible square-integrable representations with the prescribed unitary central
character.

The proof applies `ellipticSupportedOrbitalCharacterExpansion_of_unitaryDivisionTransfer`.
That reduction transports the conjugate of the weighted orbital integral to the
unit group of a central division algebra, expands it as a finite sum of irreducible
traces, and uses the Jacquet–Langlands character relation to obtain the expansion
on `GL_n(F)`. The reduction's paired Markdown gives the details, including the
central-character comparison and the coefficients after conjugation.

`Langlands.JacquetLanglands.unitaryDivisionTransferExistence` supplies the inverse
transfer required by the reduction. Both the reduction and transfer are instantiated
at `{u, uV, 0}`, using universe `0` for the intermediate representation spaces
on the division algebra side.

The expansion is the untwisted case of Henniart–Lemaire (2011), II.4.9 and II.4.10,
Lemme 1 (printed pp. 92–93), for test functions with the stated support. Kazhdan
(1986), Theorems C and D (printed p. 5), relates orbital integrals and character
restrictions for groups with compact centre. The statement's paired Markdown gives
the full citations and explains these formulations.
