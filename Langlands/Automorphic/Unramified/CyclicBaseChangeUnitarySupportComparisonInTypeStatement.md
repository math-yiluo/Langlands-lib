# Cyclic base change comparison for unitary supports with number fields in `Type`

```lean
Langlands.Automorphic.IsobaricData.CyclicBaseChangeUnitarySupportComparisonInTypeStatement.{uK, uV, uP} : Prop
```

This abbreviation specializes the Library proposition
`Langlands.Automorphic.IsobaricData.CyclicBaseChangeUnitarySupportComparisonStatement`.
[Original statement](CyclicBaseChangeUnitarySupportComparisonStatement.md)

The original universe list `.{uK, uV, uF, uE, uP, uQ}` becomes
`.{uK, uV, 0, 0, uP, uP}`. Both number fields `F` and `E` therefore lie in
`Type`, and both isobaric presentations use universe `uP`. The p-adic fields
retain universe `uK`, and the local representations retain universe `uV`.

A proof of the original proposition gives this comparison by specializing its
universe parameters, since the abbreviation unfolds to that instance.
