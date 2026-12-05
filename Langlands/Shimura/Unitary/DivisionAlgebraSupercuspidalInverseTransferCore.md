# Transfer to `GL_{r+1}` of the supercuspidal division class, from the comparison

The module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalInverseTransferCore` proves
`divisionAlgebraSupercuspidalInverseTransfer_of_inputs`.

## Statement

`DivisionAlgebraSupercuspidalInverseTransferStatement` follows from the normalized range
comparison (`DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement`), the spectral
expansion of the cuspidal `L²([GL_n])` (`GeneralLinearCuspidalTestSpectralExpansionStatement`),
the exact restricted trace factorization
(`GroupSchemeL2ExactRestrictedTraceFactorizationStatement`),
`DivisionOutsideComponentsPlaceLevelStatement`, the local genericity of cuspidal summands
(`GeneralLinearCanonicalCuspidalLocalGenericityStatement`), the archimedean statements
(`ArchimedeanUnitaryCharacterSeparationStatement`, `ArchimedeanUnitaryTraceClassStatement`),
`SupercuspidalCoefficientDivisionMatchingTraceStatement` and `JacquetLanglandsCharZeroStatement`.

## Proof

The setup is that of `divisionAlgebraSupercuspidalUniqueness_of_inputs` (module
`Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalUniquenessCore`): the local models at `v₀`
and `v₁` are `F_{v₀} ⊗ A` and `F_{v₁} ⊗ A` with the identity charts; the normalized range
comparison is applied with the Haar measures of the two-place choices; the compactness of the
quotient gives a Hilbert sum decomposition of `L²([G'])` into irreducible summands with trace
expansion; the spectral expansion gives the cuspidal summands of `L²([GL_n])` with strong
multiplicity one; the exact factorization gives factorization data for the members of both
families. The conclusion is `exists_globalTransfer_of_isSupercuspidalDivisionSummand`.
