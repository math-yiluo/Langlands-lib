# Uniqueness in the supercuspidal division class, from the comparison

The module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalUniquenessCore` proves
`divisionAlgebraSupercuspidalUniqueness_of_inputs`.

## Statement

Assume the normalized range comparison
(`DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement`), the spectral expansion of the
cuspidal `L²([GL_n])` (`GeneralLinearCuspidalTestSpectralExpansionStatement`), the exact
restricted trace factorization (`GroupSchemeL2ExactRestrictedTraceFactorizationStatement`),
`DivisionOutsideComponentsPlaceLevelStatement`, the local genericity of cuspidal summands
(`GeneralLinearCanonicalCuspidalLocalGenericityStatement`), the archimedean statements
(`ArchimedeanUnitaryCharacterSeparationStatement`, `ArchimedeanUnitaryTraceClassStatement`),
`SupercuspidalCoefficientDivisionMatchingTraceStatement` and `JacquetLanglandsCharZeroStatement`.
Let `A` be a central division algebra of dimension `(r + 1)²` over a number field `F` with the
two-place datum at `v₀ ≠ v₁` (`IsTwoPlaceDivisionDatum`). Then, for the canonical quotient `L²`
of the unit group of `A`:

1. two closed irreducible subrepresentations in the class `IsSupercuspidalDivisionSummand A r v₀`
   with a common finite constituent at every finite place outside a finite set are equal;
2. every closed irreducible subrepresentation has a finite constituent at every finite place.

## Proof

The setup is that of `Langlands.TraceFormula.TwoPlaceAssembly`, with the local models at `v₀`
and `v₁` taken to be `F_{v₀} ⊗ A` and `F_{v₁} ⊗ A` themselves (module topology, division ring
structure from the two-place datum, charts the identity): the
normalized range comparison is applied with the Haar measures of the two-place choices, the
compactness of the quotient gives a Hilbert sum decomposition `P₁` of `L²([G'])` into
irreducible summands with trace expansion (`compactQuotientSummandExpansion_unfold`), the
spectral expansion gives the family `P₂` of cuspidal summands of `L²([GL_n])` with strong
multiplicity one, and the exact factorization gives factorization data for the members of both
families. Clause 1 is `eq_of_isSupercuspidalDivisionSummand`, clause 2 is
`exists_isFiniteConstituent`.
