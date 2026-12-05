# Transfer from `GL_{r+1}` to a central division algebra: proof of the reduction

The module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalGlobalTransferReductionProof`
proves `divisionAlgebraHeckeClassFiniteness_of_placeLevel` and
`divisionAlgebraSupercuspidalGlobalTransferReduction :
DivisionAlgebraSupercuspidalGlobalTransferReductionStatement`.

## Declarations

- `divisionAlgebraHeckeClassFiniteness_of_placeLevel`: `DivisionOutsideComponentsPlaceLevelStatement`
  implies `DivisionAlgebraHeckeClassFinitenessStatement`, by
  `divisionHeckeClassPlaceLevelReduction`, `divisionHeckeClassCommonLevelReduction` and
  `divisionAlgebraHeckeClassFinitenessReduction`, the latter applied with the Library theorems
  `divisionAlgebraUnitsCompactQuotient`, `RestrictionSplitCentre.compactQuotientFixedLevelFiniteness`
  and `cuspidalRealizationArchimedeanIsotypic`.
- `divisionAlgebraSupercuspidalGlobalTransferReduction`: given the place-level bound and the
  local correspondence, unfold the two-place datum and the source class, and apply
  `divisionAlgebraSupercuspidalGlobalTransfer_of_remaining` with the restricted trace
  factorization `groupSchemeL2RestrictedTraceFactorization`, the finiteness of the previous item
  and the local correspondence. Its conclusion `HasGlobalTransfer` is the existence of a closed
  irreducible summand in the relation `IsDivisionAlgebraGlobalTransfer`. The square integrability
  at `v₀` that it asks for follows from supercuspidality
  (`LocalRealization.isSquareIntegrable_of_isSupercuspidal`) and the unitarizability of the local
  components of a realization with unitary central character
  (`isUnitarizable_of_hasUnitaryCentralCharacter`,
  `CuspidalSpectralPresentation.localComponent_isUnitarizable`).
