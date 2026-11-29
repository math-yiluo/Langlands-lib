# Proof that the Artin–Schreier line `Lψ(c/t)` has slope one

`Langlands.Henniart.Laumon.artinSchreierPoleOne` proves `ArtinSchreierPoleOneStatement` of
`Langlands.Correspondence.Laumon.ArtinSchreierBreak`, Laumon (1987), Exemple (2.1.2.8), p. 154,
for a pole of order one with coefficient `c` and the Lang equation of a finite field `k₀`. For finite
fields `k₀ ⊆ k`, a prime `ℓ` and a nontrivial additive character `ψ : k₀ → PadicAlgCl ℓ`:

1. for every `c ∈ k`, `artinSchreierCharacter k₀ k ψ c` has the values `artinSchreierValue`,
   and its line is continuous and has a finite model;
2. for `c ≠ 0`, every character with these values has the single slope `1` and Swan conductor
   `1`;
3. for `c ≠ c'`, the ratio `χ χ'⁻¹` of characters with the values for `c` and `c'` has the
   single slope `1` and Swan conductor `1`.

[Statement and definitions](ArtinSchreierBreak.md)

Write `X = LaurentSeries k`, with the Library's `Langlands.LocalField.Laurent.valuativeRel k`,
`Ω = SeparableClosure X`, `q = Nat.card k₀`, `u = artinSchreierRoot k₀ k c` and
`a_σ = artinSchreierTranslation k₀ k c σ`. The proof follows the pole computation of the
statement's Markdown page and uses four modules:

- `Langlands.FieldTheory.FiniteFieldLangKernel`: the Lang map `x ↦ x^q − x`.
  [Lang kernel](../../FieldTheory/FiniteFieldLangKernel.md)
- `Langlands.Correspondence.Laumon.ArtinSchreierCharacter`: the specifications of `u` and
  `a_σ`, the character and its open kernel. [Character](ArtinSchreierCharacter.md)
- `Langlands.Correspondence.Laumon.CharacterLineSlope`: continuity, finite models and the
  slope of a character line with one break. [Character lines](CharacterLineSlope.md)
- `Langlands.Correspondence.Laumon.ArtinSchreierRamification`: the lower and upper groups of
  `X(u)/X`. [Ramification](ArtinSchreierRamification.md)

## The finite extension `X(π)` (section `Field`)

- `artinSchreierField k₀ k c` is the intermediate field `X⟮π⟯` of `Ω/X`, `π = u⁻¹`;
  `artinSchreierRoot_mem_field`: it contains `u = π⁻¹`.
- `map_artinSchreierField_le`: every `σ ∈ Gal(Ω/X)` maps it into itself, since
  `σ π = (u + a_σ)⁻¹` (`artinSchreierTranslation_spec`).
- Instances: it is finite-dimensional over `X`, since `π` is algebraic, and Galois over `X`. It is
  separable as a subextension of `Ω`, and normal by Mathlib's `normal_iff_forall_map_le'` and
  the previous item. `artinSchreierGaloisField k₀ k c` is the same field as a
  `FiniteGaloisIntermediateField`.
- `artinSchreierFieldRoot`, `artinSchreierFieldRoot_spec`: `u` as an element of `X(π)`, with
  `u^q − u = c/t`.
- `exists_aeval_inv_artinSchreierFieldRoot`: every element of `X(π)` is a polynomial over `X`
  in `π` (Mathlib's `adjoin_simple_toSubalgebra_of_isAlgebraic` and
  `Algebra.adjoin_singleton_eq_range_aeval`). This is the hypothesis `hgen` of
  `ArtinSchreierRamification`.

## Upper groups (section `Upper`)

Let `c ≠ 0`.

- `exists_algEquiv_artinSchreierRoot_eq_add`: for every `a ∈ k₀` some `σ ∈ Gal(Ω/X)` has
  `σ u = u + a`. The polynomial `X^q − X − c/t` is irreducible over `X` (weil-conjectures
  `LaurentSeries.irreducible_X_pow_sub_X_sub_C_single`) and monic. It is therefore the minimal
  polynomial of each of its roots `u` and `u + a`
  (`Langlands.FieldTheory.pow_card_sub_add_map`). Since `Ω/X` is normal, two elements with the
  same minimal polynomial lie in one orbit (Mathlib's `Normal.minpoly_eq_iff_mem_orbit`).
- `localUpperRamificationGroup_one_artinSchreier`,
  `localUpperRamificationGroup_artinSchreier_eq_bot`: the upper groups of the finite Galois
  extension `X(π)/X` are the whole group at `1` and trivial at every `v > 1`. These are
  `upperRamificationGroup_one_eq_top` and `upperRamificationGroup_eq_bot_of_one_lt` of
  `ArtinSchreierRamification` for the root `artinSchreierFieldRoot`.
- `exists_mem_localAbsoluteUpperRamificationGroup_one`: for every `a ∈ k₀` some `σ` in the
  absolute upper group `G^1 = localAbsoluteUpperRamificationGroup X Ω 1` has `σ u = u + a`.
  By `Langlands.Ramification.Wintenberger.localAbsoluteUpperFiniteImage`, the restriction
  `absoluteFiniteRestriction` maps `G^1` onto `Gal(X(π)/X)^1`, which is the whole group. Take
  `τ` from the first item and an element `σ ∈ G^1` with the same restriction to `X(π)`. Then
  `σ u = τ u`, as `u ∈ X(π)`.
- `apply_artinSchreierRoot_of_mem_localAbsoluteUpperRamificationGroup`: for `v > 1` every
  `σ ∈ G^v` fixes `u`. Its restriction lies in `Gal(X(π)/X)^v = 1`.

## The character (section `Character`)

- `finiteDimensional_adjoin_range_addChar`: the values of an additive character of a finite
  group generate an extension of finite degree. Each value is a root of unity, hence integral.
- `artinSchreierCharacter_break`: for `ψ ≠ 1` and `c ≠ 0`, `χ_c = artinSchreierCharacter k₀ k ψ c`
  is nontrivial on `G^1` and trivial on every `G^v` with `v > 1`. Choose `b` with `ψ b ≠ 1`
  (Mathlib's `AddChar.ne_one_iff`) and `σ ∈ G^1` with `σ u = u − b`. Then `a_σ = −b`
  (`artinSchreierTranslation_eq_of_apply_eq`) and `χ_c(σ) = ψ(b) ≠ 1`. For `v > 1` and `σ ∈ G^v`,
  `σ u = u`, so `a_σ = 0` and `χ_c(σ) = 1`.
- `slopeSupport_ladicSwan_artinSchreierCharacter`: hence the line of `χ_c` has `slopeSupport`
  equal to `{1}` and `ladicSwan` equal to `1`. Apply
  `slopeSupport_ladicCharacterLine_of_break` and `ladicSwan_ladicCharacterLine_of_break` with
  `μ = 1`. The kernel is closed because it is open (`isOpen_ker_artinSchreierCharacter`).

## The theorem

`artinSchreierPoleOne` introduces the data and the instance `valuativeRel k` and proves the
three clauses.

1. The character is `artinSchreierCharacter k₀ k ψ c`, with the values `artinSchreierValue` by
   `artinSchreierCharacter_apply_eq_value`. It is continuous by
   `isLadicContinuous_ladicCharacterLine`, as its kernel is open. It is defined over the field
   `ℚ_ℓ(ψ(k₀))` generated by the values of `ψ` (`isLadicDefinedOverFiniteExtension_ladicCharacterLine`
   with `finiteDimensional_adjoin_range_addChar`).
2. A character `χ` with the values is `χ_c` (`eq_artinSchreierCharacter`). The claim is
   `slopeSupport_ladicSwan_artinSchreierCharacter`.
3. By `eq_artinSchreierCharacter` and `artinSchreierCharacter_mul_inv`, `χ χ'⁻¹ = χ_{c−c'}`
   with `c − c' ≠ 0`, and the previous clause applies.

The hypothesis `ψ ≠ 1` is used only in clauses 2 and 3.

## Axioms and sources

`#print axioms artinSchreierPoleOne` reports `propext`, `Classical.choice` and `Quot.sound`.
The module imports `Langlands.Correspondence.Laumon.ArtinSchreierCharacter`,
`Langlands.Correspondence.Laumon.ArtinSchreierRamification`,
`Langlands.Correspondence.Laumon.CharacterLineSlope`,
`Langlands.LocalFactor.Ramification.Wintenberger.Absolute` and the weil-conjectures module
`WeilConjectures.Mathlib.RingTheory.LaurentSeries` (commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`), which states
`LaurentSeries.irreducible_X_pow_sub_X_sub_C_single`.

- Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, `laumon-1987-fourier-weil`, SHA-256
  `c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`, Exemple (2.1.2.8),
  p. 154, and Exemple (1.1.3), pp. 138–139.
- Serre, *Local Fields*, `serre-1979-local-fields`, SHA-256
  `109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`, Chapter IV, §2,
  Exercise 5, p. 72, and §3, Proposition 14 (Herbrand's theorem, `(G/H)^v = G^v H/H`), p. 74. The finite-image
  theorem `localAbsoluteUpperFiniteImage` is the passage to the limit of this proposition.
