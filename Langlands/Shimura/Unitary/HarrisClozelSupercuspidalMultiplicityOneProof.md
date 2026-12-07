# Multiplicity one for the Harris–Clozel summand: proof

The module `Langlands.Shimura.Unitary.HarrisClozelSupercuspidalMultiplicityOneProof` proves
`harrisClozelSupercuspidalMultiplicityOne : HarrisClozelSupercuspidalMultiplicityOneStatement`,
with no premises.

The statement is the multiplicity one of a closed irreducible summand of the quotient `L²` of the
unit group of the Harris division algebra whose constituent at the division place `v` is a
division local transfer of the supercuspidal component at `v` of a cuspidal presentation
(Clozel 1991, Théorème 3.3 (ii), printed p. 108). It and its relation with
`DivisionAllPlacesUniquenessStatement` are described in the Markdown of
`HarrisClozelSupercuspidalCorollariesStatement`.

## Proof

`harrisClozelSupercuspidalCorollaries` proves `HarrisClozelSupercuspidalCorollariesStatement`:
`DivisionAlgebraSupercuspidalGlobalTransferStatement` and
`DivisionAlgebraSupercuspidalMultiplicityOneStatement` imply
`HarrisClozelSupercuspidalGlobalJLStatement` and `HarrisClozelSupercuspidalMultiplicityOneStatement`.
The theorem is the second conclusion. The two premises are supplied by their reductions applied
to the Library's proofs of the inputs:

- `divisionAlgebraSupercuspidalGlobalTransferReduction` applied to
  `DivisionHeckeClass.divisionOutsideComponentsPlaceLevel` and
  `JacquetLanglands.jacquetLanglandsCharZero.{0, 0, 0}`;
- the first conclusion of `divisionAlgebraSupercuspidalUniquenessReduction` applied to
  `DivisionHeckeClass.divisionOutsideComponentsPlaceLevel`,
  `JacquetLanglands.supercuspidalCoefficientDivisionMatchingTrace.{0, 0, 0}` and
  `JacquetLanglands.jacquetLanglandsCharZero.{0, 0, 0}`.

The Markdown of
`Langlands.Shimura.Unitary.HarrisClozelSupercuspidalCorollariesProof` explains why the Harris
datum is a two-place datum and the summand is in the supercuspidal division class.
