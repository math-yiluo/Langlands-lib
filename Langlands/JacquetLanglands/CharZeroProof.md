# The local Jacquet–Langlands correspondence in characteristic zero

`jacquetLanglandsCharZero` proves the Library's
`JacquetLanglandsCharZeroStatement.{u, uV, uW}` with all three universe
parameters free. The statement is the case `m = 1` of the Théorème principal
of Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques* (Bernstein–Deligne–Kazhdan–Vignéras 1984), introduction, printed
p. 34. It also includes two properties from item d (printed pp. 34–35):
equality of central characters and compatibility with twists. The module
`Langlands.JacquetLanglands.Statements` and its Markdown give the details.

## Proof

The proof applies `jacquetLanglandsCharZero_of_inputs` from
`Langlands.JacquetLanglands.CharZeroReduction` to three Library theorems:

- `squareIntegrableTransferExistence.{u, uV, uW}`
  (`Langlands.JacquetLanglands.SquareIntegrableTransferProof`), which proves
  `SquareIntegrableTransferExistenceStatement`: transfer from irreducible
  square-integrable representations of `GL_n(F)` to `Dˣ`;
- `unitaryDivisionTransferExistence.{u, uV, uW}`
  (`Langlands.JacquetLanglands.CorrespondenceInputs.UnitaryDivisionTransferProof`),
  which proves `UnitaryDivisionTransferExistenceStatement`: transfer from
  irreducible admissible representations of `Dˣ` with unitary central
  character to `GL_n(F)`;
- `Langlands.BaseChange.ellipticDiscreteTraceSeparation.{u, 0, uV, uV}`
  (`Langlands.BaseChange.EllipticDiscreteTraceSeparationProof`), which proves
  `EllipticDiscreteTraceSeparationStatement` with index universe `0` and both
  representation-carrier universes `uV`. If the character distribution of an
  irreducible essentially square-integrable representation of `GL_n(F)` lies,
  on regular elliptic tests, in the span of a finite family of such
  distributions, then the representation is equivalent to a member of the
  family.

The reduction module explains how these inputs give existence in both
directions, uniqueness on both sides, and compatibility with central
characters and twists.
