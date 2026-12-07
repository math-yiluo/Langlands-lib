# Multiplicity one in the supercuspidal division class: proof

The module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalMultiplicityOneProof` proves
`divisionAlgebraSupercuspidalMultiplicityOne :
DivisionAlgebraSupercuspidalMultiplicityOneStatement`, with no premises.

The statement and its sources (Clozel 1991, Théorème 3.3 (ii); Flath 1981, Lemma 6.5;
Badulescu 2008, Theorem 5.1 (b)) are described in the Markdown of
`DivisionAlgebraSupercuspidalMultiplicityOneStatement`.

## Proof

`divisionAlgebraSupercuspidalUniquenessReduction` proves
`DivisionAlgebraSupercuspidalUniquenessReductionStatement`: from
`DivisionHeckeClass.DivisionOutsideComponentsPlaceLevelStatement`,
`JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceStatement.{0, 0, 0}` and
`JacquetLanglands.JacquetLanglandsCharZeroStatement.{0, 0, 0}` follow
`DivisionAlgebraSupercuspidalMultiplicityOneStatement` and
`DivisionAlgebraSupercuspidalRigidityStatement`. The theorem is the first of the two conclusions,
with the premises given by the Library's proofs:

- `Langlands.Automorphic.DivisionHeckeClass.divisionOutsideComponentsPlaceLevel` (module
  `Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelProof`);
- `Langlands.JacquetLanglands.supercuspidalCoefficientDivisionMatchingTrace` (module
  `Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceProof`), at the
  universes `0, 0, 0`;
- `Langlands.JacquetLanglands.jacquetLanglandsCharZero`, the local Jacquet–Langlands
  correspondence in characteristic zero (module `Langlands.JacquetLanglands.CharZeroProof`), at
  the universes `0, 0, 0`.

The route of the reduction is described in the Markdown of
`Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalUniquenessReductionProof` and of
`Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalRigidityProof`.
