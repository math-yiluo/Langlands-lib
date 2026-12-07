# Transfer from `GL_{r+1}` to a central division algebra: proof

The module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalGlobalTransferProof` proves
`divisionAlgebraSupercuspidalTwoPlaceGlobalTransfer :
DivisionAlgebraSupercuspidalGlobalTransferStatement`, with no premises.

The statement, its setting (a central division algebra of dimension `(r + 1)²` over a number
field, division at two distinct finite places and split at every other place) and its sources
(Clozel 1991, Théorème 3.3 (i); Deligne–Kazhdan–Vignéras 1984, §B.1) are described in the
Markdown of `DivisionAlgebraSupercuspidalGlobalTransferStatement`.

## Proof

`divisionAlgebraSupercuspidalGlobalTransferReduction` proves
`DivisionAlgebraSupercuspidalGlobalTransferReductionStatement`: the statement follows from
`DivisionHeckeClass.DivisionOutsideComponentsPlaceLevelStatement` and from
`JacquetLanglands.JacquetLanglandsCharZeroStatement.{0, 0, 0}`. The theorem applies it to the
Library's proofs of the two premises:

- `Langlands.Automorphic.DivisionHeckeClass.divisionOutsideComponentsPlaceLevel` (module
  `Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelProof`);
- `Langlands.JacquetLanglands.jacquetLanglandsCharZero`, the local Jacquet–Langlands
  correspondence in characteristic zero (Deligne–Kazhdan–Vignéras 1984, Théorème principal;
  module `Langlands.JacquetLanglands.CharZeroProof`), at the universes `0, 0, 0`.

The route of the reduction (the simple trace formula comparison, the finiteness of Hecke classes
on the division side derived from the place-level bound, and the local correspondence at the
division places) is described in the Markdown of
`Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalGlobalTransferReductionProof`.
