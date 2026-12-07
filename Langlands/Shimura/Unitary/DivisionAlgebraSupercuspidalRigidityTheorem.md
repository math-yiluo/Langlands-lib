# Rigidity of the supercuspidal division class: proof

The module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalRigidityTheorem` proves
`divisionAlgebraSupercuspidalRigidity : DivisionAlgebraSupercuspidalRigidityStatement`, with no
premises.

The statement and its sources are described in the Markdown of
`DivisionAlgebraSupercuspidalRigidityStatement`.

## Proof

`divisionAlgebraSupercuspidalUniquenessReduction` proves
`DivisionAlgebraSupercuspidalUniquenessReductionStatement`: from
`DivisionHeckeClass.DivisionOutsideComponentsPlaceLevelStatement`,
`JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceStatement.{0, 0, 0}` and
`JacquetLanglands.JacquetLanglandsCharZeroStatement.{0, 0, 0}` follow
`DivisionAlgebraSupercuspidalMultiplicityOneStatement` and
`DivisionAlgebraSupercuspidalRigidityStatement`. The theorem is the second of the two
conclusions, with the premises given by the Library's proofs:

- `Langlands.Automorphic.DivisionHeckeClass.divisionOutsideComponentsPlaceLevel` (module
  `Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelProof`);
- `Langlands.JacquetLanglands.supercuspidalCoefficientDivisionMatchingTrace` (module
  `Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceProof`), at the
  universes `0, 0, 0`;
- `Langlands.JacquetLanglands.jacquetLanglandsCharZero`, the local Jacquet–Langlands
  correspondence in characteristic zero (module `Langlands.JacquetLanglands.CharZeroProof`), at
  the universes `0, 0, 0`.

The module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalRigidityProof` holds the
reduction `divisionAlgebraSupercuspidalRigidity_of_inputs` used by the uniqueness reduction; its
Markdown describes the route of the proof.
