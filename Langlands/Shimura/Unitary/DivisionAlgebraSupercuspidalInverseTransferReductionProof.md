# Transfer to `GL_{r+1}` of the supercuspidal division class: proof of the reduction

The module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalInverseTransferReductionProof`
proves `divisionAlgebraSupercuspidalInverseTransferReduction :
DivisionAlgebraSupercuspidalInverseTransferReductionStatement`.

## Proof

Given `DivisionOutsideComponentsPlaceLevelStatement`,
`SupercuspidalCoefficientDivisionMatchingTraceStatement` and `JacquetLanglandsCharZeroStatement`,
the conclusion is `divisionAlgebraSupercuspidalInverseTransfer_of_inputs`, applied with the
proved Library theorems for its other inputs:

- `divisionAlgebraCuspidalRangeNormalizedTraceComparison` (normalized range comparison);
- `generalLinearCuspidalTestSpectralExpansion` (spectral expansion of the cuspidal `L²([GL_n])`);
- `groupSchemeL2ExactRestrictedTraceFactorizationReduction` applied to
  `finitePlaceFactorOccurrence`, `infiniteFactorOccurrence` and
  `Hecke.integralFamilyCornerCommutativity` (exact restricted trace factorization);
- `generalLinearCanonicalCuspidalLocalGenericity` (local genericity of cuspidal summands);
- `archimedeanUnitaryCharacterSeparation` and `archimedeanUnitaryTraceClass`.

The route of the proof is described in the Markdown of
`DivisionAlgebraSupercuspidalInverseTransferReductionStatement` and of the modules below.

## Modules of the proof

1. The modules of the proof of `DivisionAlgebraSupercuspidalUniquenessReductionStatement`
   (the comparison with a cuspidal factor at the first division place, the finiteness of the
   fibres, the counting of summands and the local data), which this proof reuses.
2. `Langlands.Representation.Hecke.PullbackCharacterEquivalence` (equivalence of irreducible
   smooth representations whose Hecke characters correspond under a measure-preserving
   isomorphism) and `Langlands.Automorphic.GeneralLinearCuspidalSummandPresentation` (an
   irreducible cuspidal summand of `L²([GL_{r+1}])` as a presented cuspidal realization).
3. `Langlands.TraceFormula.RangeTwoPlacePartner`: the summand of `L²([GL_{r+1}])` matching a
   division summand of supercuspidal type.
4. `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalSummandClass` (the member of a Hilbert
   sum carrying a summand of the class) and
   `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalInverseTransferAssembly` (the transfer
   relation from local and archimedean correspondences of the components).
5. `Langlands.TraceFormula.SupercuspidalInverseTransferSummand`
   (`exists_globalTransfer_of_isSupercuspidalDivisionSummand`) and
   `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalInverseTransferCore`
   (`divisionAlgebraSupercuspidalInverseTransfer_of_inputs`).
