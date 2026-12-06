# Central characters of Jacquet–Langlands pairs

This module proves `jacquetLanglandsCentralCharacterCompatibility`: for a
nonarchimedean local field `F` of characteristic zero and a finite-dimensional
central division algebra `D` over `F` with its module topology, the Library's
`JacquetLanglandsCentralCharacterCompatibility F D n` holds under the hypothesis
`IrreducibleDivisionUnitsFiniteDimensional F D`
(`Langlands.JacquetLanglands.CharacterStatements`: irreducible smooth
representations of `Dˣ` are finite-dimensional). This is the property "égalité
des caractères centraux" of Deligne–Kazhdan–Vignéras (in
Bernstein–Deligne–Kazhdan–Vignéras 1984), introduction, item d, printed p. 34;
Badulescu 2008 (`0704.2920.tex`, lines 501–503) states it in the same form.

## Main declarations

The imported `BaseChange.hasCharacterValue_mul_left_of_scalar` sends a character
value `b` at `g` to `d * b` at `a * g` whenever `a` acts by the scalar `d`.

- `exists_hasScalarCharacter_generalLinear`, `scalarToCenterUnits`,
  `exists_hasScalarCharacter_divisionUnits`: Schur's lemma for irreducible
  admissible representations (the Library's `admissibleSchur_centralCharacter`)
  gives central characters along the scalar matrices and along `Fˣ ⊆ Dˣ`.
- `IsJacquetLanglandsPair.exists_centralCharacter`: choose a regular unit `g'`
  in the kernel of the finite-dimensional `ρ'` (`exists_isRegular_mem`, with the
  kernel open by `isOpen_setOf_eq_one`) and a corresponding `g`
  (`exists_corresponds`, with `reducedDegree_eq_of_finrank` giving reduced degree
  `n`). Multiplying `g` and `g'` by the same central `z` keeps them corresponding
  (`Corresponds.scalar_mul`). The character of `ρ'` at `g'` is
  `dim ρ' ≠ 0` and at `z g'` it is `ω'(z) dim ρ'`; at `g` and `z g` the character
  of `ρ` is `(-1)^(n-1)` times these, and also `ω(z)` times its value at `g`.
  Cancelling `(-1)^(n-1) dim ρ'` gives `ω = ω'`.

## Imported results

`exists_isRegular_mem` (`Langlands.JacquetLanglands.DivisionRegularDensity`),
`isOpen_setOf_eq_one` and `reducedDegree_eq_of_finrank`
(`Langlands.JacquetLanglands.DivisionTraceIndependence`) and
`Corresponds.scalar_mul` (`Langlands.JacquetLanglands.TransportedEllipticCharacter`)
are Library results used here.
