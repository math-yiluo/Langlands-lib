# Transfer to `GL_{r+1}` of the supercuspidal division class: proof

The module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalInverseTransferProof` proves
`divisionAlgebraSupercuspidalInverseTransfer :
DivisionAlgebraSupercuspidalInverseTransferStatement`, with no premises.

The statement and its sources are described in the Markdown of
`DivisionAlgebraSupercuspidalInverseTransferStatement`.

## Proof

`divisionAlgebraSupercuspidalInverseTransferReduction` proves
`DivisionAlgebraSupercuspidalInverseTransferReductionStatement`: the statement follows from
`DivisionHeckeClass.DivisionOutsideComponentsPlaceLevelStatement`,
`JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceStatement.{0, 0, 0}` and
`JacquetLanglands.JacquetLanglandsCharZeroStatement.{0, 0, 0}`. The theorem applies it to the
Library's proofs of the three premises:

- `Langlands.Automorphic.DivisionHeckeClass.divisionOutsideComponentsPlaceLevel` (module
  `Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelProof`);
- `Langlands.JacquetLanglands.supercuspidalCoefficientDivisionMatchingTrace` (module
  `Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceProof`), the matched
  pair of a coefficient of a supercuspidal representation of `GL_n(F)` and a test function on
  `Dˣ` with the trace relation, at the universes `0, 0, 0`;
- `Langlands.JacquetLanglands.jacquetLanglandsCharZero`, the local Jacquet–Langlands
  correspondence in characteristic zero (module `Langlands.JacquetLanglands.CharZeroProof`), at
  the universes `0, 0, 0`.

The route of the reduction is described in the Markdown of
`Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalInverseTransferReductionProof` and of the
modules it lists.
