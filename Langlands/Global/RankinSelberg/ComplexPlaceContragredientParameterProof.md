# The complex-place parameter of a contragredient cuspidal realization

Module: `Langlands.Global.RankinSelberg.ComplexPlaceContragredientParameterProof`.

Main theorem:
`Langlands.Global.RankinSelbergGlobal.complexPlaceContragredientParameter :
ComplexPlaceContragredientParameterStatement.{u}`.

## What is proved

`ComplexPlaceContragredientParameterStatement` is stated in
`Langlands.Global.RankinSelberg.ComplexPlaceFunctionalEquationReduction`, where it is one of the
premises of the complex-place functional equation reductions; see that module's Markdown for the
statement and its mathematical background.
[Statement](ComplexPlaceFunctionalEquationReduction.md)

Let `F` be a number field with compact adele quotient and let `T`, `Td` be actual cuspidal
realizations of `GL_(r+1)` over `F` such that `Td` is contragredient to `T`
(`OperatorRealization.IsContragredientOf Td.realization T.realization`). Let `w` be a complex
place of `F`, `d` a parameter of `T` at `w` and `dd` a parameter of `Td` at `w`
(`OperatorRealization.HasComplexPlaceParameter`). Then `dd` is a permutation of
`d.map ComplexCharacterData.inv`, the list of the inverse characters of `d`.

The theorem has no hypotheses and holds at every universe `u` of the number field. Its axioms
are only `propext`, `Classical.choice` and `Quot.sound`.

## Proof

The proof is the single term

```lean
complexPlaceContragredientParameterReduction.{u} complexPlaceParameterIrreducible.{u}
  complexStandardPairingParameter
```

It applies three theorems of the Library:

- `complexPlaceContragredientParameterReduction :
  ComplexPlaceContragredientParameterReductionStatement.{u}` (module
  `Langlands.Global.RankinSelberg.ComplexPlaceContragredientReduction`). The statement, from
  `Langlands.Global.RankinSelberg.ComplexPlaceContragredientPremises`, says that
  `ComplexPlaceParameterIrreducibleStatement.{u}` and `ComplexStandardPairingParameterStatement`
  together imply `ComplexPlaceContragredientParameterStatement.{u}`. From the contragredient
  pairing between `T` and `Td`, the irreducibility of `T` and the equivariant embeddings of the
  parameters, its proof obtains a nonzero `(𝔤, K)`-invariant bilinear form between the
  `U(r+1)`-finite complex standard modules of `d` and `dd`
  (`exists_complexStandardInvariantPairing`), to which the local pairing premise is applied.
  [Reduction](ComplexPlaceContragredientReduction.md)
- `complexPlaceParameterIrreducible : ComplexPlaceParameterIrreducibleStatement.{u}` (module
  `Langlands.Global.RankinSelberg.ComplexPlaceParameterIrreducibleProof`): the `U(r+1)`-finite
  complex standard module of a parameter of an actual cuspidal realization at a complex place
  is irreducible. The reduction uses it for `T` with `d` and for `Td` with `dd`.
  [Irreducibility premise](ComplexPlaceParameterIrreducibleProof.md)
- `complexStandardPairingParameter : ComplexStandardPairingParameterStatement` (module
  `Langlands.Global.RankinSelberg.ComplexStandardPairingParameterProof`): if the
  `U(n)`-finite complex standard modules of two lists `d`, `dd` of `n` characters are
  irreducible and carry a nonzero `(𝔤, K)`-invariant bilinear pairing, then `dd` is a
  permutation of the inverse characters of `d`. Its proof identifies the `U(n)`-finite dual
  of the standard module of `d` with the standard module of the inverse characters and then
  applies the uniqueness half of the Langlands classification for `GL_n(ℂ)`.
  [Local pairing premise](ComplexStandardPairingParameterProof.md)
