# Twist compatibility of the Jacquet–Langlands relation

This module proves, for every nonarchimedean local field `F` of
characteristic zero, every finite-dimensional central division algebra `D`
over `F` with its module topology and every `n`, the Library's
`JacquetLanglandsTwistCompatibility F D n`
(`Langlands.JacquetLanglands.Statements`): if `IsJacquetLanglandsPair F D n ρ ρ'`
and `χ : Fˣ →* ℂˣ` has open kernel, then the twists `twist (χ ∘ det) ρ` and
`twist (χ ∘ Nrd) ρ'` are again a Jacquet–Langlands pair. Here `det` is
`GeneralLinear.determinant` and `Nrd` is
`BinaryElementary.Reduced.coefficientNorm F D`. The theorem is
`jacquetLanglandsTwistCompatibility`; it is the property "torsion par un
caractère" of Deligne–Kazhdan–Vignéras, *Représentations des algèbres
centrales simples p-adiques* (in Bernstein–Deligne–Kazhdan–Vignéras 1984),
introduction, item d, printed pp. 34–35, which they note "se lit sur les
caractères".

## Main declarations

- `exists_norm_eq_fieldNormUnits_rpow` (characteristic zero): a character of
  `Fˣ` with open kernel has absolute value `|z|^r` for some real `r`, with `|·|`
  the normalized absolute value `Plancherel.fieldNormUnits F`. The proof
  transports `PadicField.TopologicalData.norm_eq_normalizedAbs_rpow_of_isOpen_ker`
  along `CharZeroLocalField.topologicalData F` and
  `PadicField.TopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs`.
- `unitaryPart χ r = χ · |·|^(-r)` with `norm_unitaryPart`,
  `isOpen_ker_unitaryPart` and `realPowerCharacter_mul_unitaryPart`.
- `IsEssentiallySquareIntegrable.twist_determinant` writes
  `χ ∘ det = |det|^r · (unitaryPart χ r ∘ det)`. The real exponent `s` of an
  essentially square-integrable `ρ` becomes `s + r` by
  `IsSquareIntegrable.unitaryTwist`.
- `IsJacquetLanglandsPair.twist` uses `continuous_coefficientNorm` to see that
  `χ ∘ Nrd` has open kernel. Irreducibility and admissibility pass to twists
  by `isIrreducible_twist_iff` and `isAdmissible_twist_iff`. At corresponding
  `g ↔ g'`, `HasCharacterValue.twist` multiplies each character value by the
  value of its twisting character, and `Corresponds.determinant_eq_coefficientNorm`
  identifies these two multipliers. Thus the common witness `c` becomes
  `χ(det g) · c`, giving `jacquetLanglandsTwistCompatibility`.

The determinant comparison, continuity of the reduced norm and preservation
of square-integrability by a unitary twist come from
`Langlands.JacquetLanglands.TransferInputs.MatchingTwists`.

## Scope

Characteristic zero is used only through `exists_norm_eq_fieldNormUnits_rpow`.
