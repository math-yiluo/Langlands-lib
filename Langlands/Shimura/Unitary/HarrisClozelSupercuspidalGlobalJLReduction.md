# Global Jacquet–Langlands for the Harris division algebra from the cuspidal trace comparison

`harrisClozelSupercuspidalGlobalJL_of_prerequisites` proves
`HarrisClozelSupercuspidalGlobalJLStatement` from these hypotheses, in order:

- `DivisionAlgebraCuspidalRangeProductTraceComparisonStatement`;
- `DivisionAlgebraUnitsCompactQuotientStatement`;
- `GroupSchemeCompactQuotientL2DecompositionStatement`;
- `GroupSchemeL2RestrictedTraceFactorizationStatement`;
- `GeneralLinearDiscreteCuspidalHeckeIsolationStatement`;
- `DivisionAlgebraHeckeClassFinitenessStatement`;
- `ArchimedeanUnitaryTraceClassStatement`;
- `ArchimedeanUnitaryCharacterSeparationStatement`;
- `JacquetLanglandsCharZeroStatement`;
- `JacquetLanglandsMatchingTraceStatement`;
- `SupercuspidalCoefficientDivisionMatchingStatement`.

The proof specializes `divisionAlgebraSupercuspidalGlobalTransfer_of_prerequisites`
(module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalGlobalTransfer`), whose
conclusion `HasGlobalTransfer` is the conclusion of the Harris statement. The Harris
division datum supplies a finite-dimensional central algebra `A` of dimension
`(r + 1)²`. The second division place is `w = conjPlace E v`. The statement's
hypotheses give that `v ≠ w`, that every nonzero element of `A` is a unit, that `A` is
division at `v` and `w`, and that `A` is split at the other finite places. Splitting at
the infinite places holds because the CM field `E` is totally complex
(`InfiniteAdeleMatrixChart.nonempty_infiniteAdeleRing_tensor_equiv_matrix`). Of the
supercuspidality hypotheses at `v` and `w`, only the one at `v` is used.

The statement is the two-place supercuspidal case of the existence assertion of Clozel,
*Représentations galoisiennes associées aux représentations automorphes autoduales de
GL(n)* (1991), §3.1, Théorème 3.3(i), p. 108, which Clozel attributes to Vignéras and to
the trace formula comparison of Arthur–Clozel (Theorem B). The proof does not follow
those sources. It applies the simple trace comparison for the matrix group and the unit
group of the division algebra with a supercuspidal test at one division place and a
regular elliptic test at the other (module
`Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalGlobalTransfer`).
