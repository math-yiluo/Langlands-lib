# The local Jacquet–Langlands correspondence from its inputs

`jacquetLanglandsCharZero_of_inputs` proves that the Library's
`JacquetLanglandsCharZeroStatement.{u, uV, uW}` follows from three inputs.

- `SquareIntegrableTransferExistenceStatement.{u, uV, uW}` gives transfer
  from square-integrable representations of `GL_n(F)`.
- `UnitaryDivisionTransferExistenceStatement.{u, uV, uW}` gives transfer
  from irreducible admissible representations of `Dˣ` with unitary central
  character.
- `Langlands.BaseChange.EllipticDiscreteTraceSeparationStatement.{u, 0, uV, uV}`
  separates essentially square-integrable representations by their traces on
  regular elliptic tests.

The existence lemmas `exists_isJacquetLanglandsSmoothPair_of_squareIntegrable`
and `exists_isJacquetLanglandsSmoothPair_of_unitary` use real-power twists to
apply the first two inputs. For uniqueness on the division side,
`IsJacquetLanglandsSmoothPair.nonempty_iso_right` uses the Library's
`irreducibleDivisionUnitsFiniteDimensional`. For uniqueness on the split side,
`IsJacquetLanglandsSmoothPair.nonempty_iso_left` combines the Library's
`regularEllipticCorrespondence` with elliptic trace separation.
`jacquetLanglandsCentralCharacterCompatibility` and
`jacquetLanglandsTwistCompatibility` supply the remaining conjuncts.
