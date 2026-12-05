# Multiplicity one and rigidity in the supercuspidal division class: proof of the reduction

The module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalUniquenessReductionProof`
proves `divisionAlgebraSupercuspidalUniquenessReduction : DivisionAlgebraSupercuspidalUniquenessReductionStatement`.

## Proof

Given `DivisionOutsideComponentsPlaceLevelStatement`,
`SupercuspidalCoefficientDivisionMatchingTraceStatement` and `JacquetLanglandsCharZeroStatement`,
the two conclusions are `divisionAlgebraSupercuspidalMultiplicityOne_of_inputs` and
`divisionAlgebraSupercuspidalRigidity_of_inputs`, applied with the proved Library theorems for
their other inputs:

- `divisionAlgebraCuspidalRangeNormalizedTraceComparison` (normalized range comparison);
- `generalLinearCuspidalTestSpectralExpansion` (spectral expansion of the cuspidal `L²([GL_n])`);
- `groupSchemeL2ExactRestrictedTraceFactorizationReduction` applied to
  `finitePlaceFactorOccurrence`, `infiniteFactorOccurrence` and
  `Hecke.integralFamilyCornerCommutativity` (exact restricted trace factorization);
- `generalLinearCanonicalCuspidalLocalGenericity` (local genericity of cuspidal summands);
- `archimedeanUnitaryCharacterSeparation` and `archimedeanUnitaryTraceClass`.

The route of the proof is described in the Markdown of
`DivisionAlgebraSupercuspidalUniquenessReductionStatement` and in the Markdown of each module
below, listed in dependency order.

## Modules of the proof

1. Local inputs: `Langlands.JacquetLanglands.SupercuspidalMatchingTraceSelection` (a matching
   test selecting a supercuspidal pair among finitely many representations),
   `Langlands.JacquetLanglands.DivisionTraceCount` (grouping traces of division representations
   by equivalence class), `Langlands.JacquetLanglands.RangeTwoPlaceLocalCount` (the local count
   at the two division places) and `Langlands.JacquetLanglands.JacquetLanglandsPairTransport`
   (transport of a pair along algebra charts).
2. The comparison with a cuspidal factor at the first division place:
   `Langlands.TraceFormula.RangeCuspidalHeckeTestTraces`,
   `Langlands.TraceFormula.RangeTwoPlaceFibreIdentity`,
   `Langlands.TraceFormula.RangeTwoPlaceIsolation` and
   `Langlands.TraceFormula.RangeTwoPlaceGlobalIdentity`, the versions without an auxiliary
   place of the Library's two-place identity.
3. Finiteness of the fibres from `DivisionOutsideComponentsPlaceLevelStatement`:
   `Langlands.TraceFormula.PlaceLevelFibreFiniteness`.
4. Counting and rigidity of summands: `Langlands.TraceFormula.RangeTwoPlaceCount`,
   `Langlands.TraceFormula.RangeTwoPlaceRigidity` and
   `Langlands.TraceFormula.SupercuspidalSummandUniqueness`.
5. From summands to closed irreducible subrepresentations:
   `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalLocalData`,
   `Langlands.TraceFormula.SupercuspidalSubrepresentationRigidity`,
   `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalUniquenessCore` and
   `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalRigidityProof`.
