# Subgroups of the units of a separable quadratic extension of a local field

Module `Langlands.ClassFieldTheory.Local.QuadraticUnitsIndex`, namespace
`Langlands.ClassFieldTheory.Local`.

## Content

Let `F` be a nonarchimedean local field with residue field `𝓀[F]` of characteristic `p` and
`q = Nat.card 𝓀[F]` elements, and let `E` be a field with `Algebra F E`. No topology or
valuation on `E` is assumed. The module defines

```text
normIntegerUnits F E = { z ∈ Eˣ | N_{E/F}(z) ∈ 𝒪[F]ˣ },
```

the preimage under the norm `Units.map (Algebra.norm F)` of the image of `𝒪[F]ˣ` in `Fˣ`
(`integerUnitsMap F`). For a separable quadratic extension `E/F` this is the unit group of the
valuation ring of `E`. The main theorem `relIndex_normIntegerUnits_of_noTorsion` states, with
`U = normIntegerUnits F E` and `v_F = normalizedUnitOrder F`: let `H` be a subgroup of `Eˣ` such
that `p` does not divide `[U : H ∩ U]` (`H.relIndex U`) and `H` has no nontrivial element of
order prime to `p`. Then

- `[U : H ∩ U] = q² - 1` if `v_F(N_{E/F}(z))` is even for every `z ∈ Eˣ` (`E/F` unramified);
- `[U : H ∩ U] = q - 1` if `v_F(N_{E/F}(z))` is odd for some `z ∈ Eˣ` (`E/F` ramified).

### Mathematical origin

Give `E` its unique structure of a local field extending that of `F` (the spectral norm). Then
`U = 𝒪[E]ˣ`, since `x` is a unit of `𝒪[E]` exactly when its norm is a unit of `𝒪[F]`. A subgroup
`H` as above meets `𝒪[E]ˣ` in the principal units of `E` (module
`Langlands.GaloisCohomology.Local.Arithmetic.PrincipalUnitsIndex`), so `[U : H ∩ U] = #𝓀[E] - 1`.
Finally `#𝓀[E] = q²` if `E/F` is unramified and `q` if it is ramified (module
`Langlands.ClassFieldTheory.Local.GaloisNormOrder`).

## Declarations

- `mem_range_integerUnitsMap_iff` (for a nonarchimedean local field `K`): `x ∈ Kˣ` is the image
  of a unit of `𝒪[K]` if and only if `normalizedUnitOrder K (.ofMul x) = 0`.
- `normIntegerUnits F E : Subgroup Eˣ`: the comap of `(integerUnitsMap F).range` under
  `Units.map (Algebra.norm F : E →* F)`.
- `mem_normIntegerUnits_iff`: `z ∈ normIntegerUnits F E ↔ normalizedUnitOrder F
  (.ofMul (Units.map (Algebra.norm F : E →* F) z)) = 0`.
- `relIndex_normIntegerUnits_of_noTorsion` (with `Algebra.IsQuadraticExtension F E`,
  `Algebra.IsSeparable F E`): for a prime `p` with `(p : 𝓀[F]) = 0` and `H : Subgroup Eˣ` with
  `¬ p ∣ H.relIndex (normIntegerUnits F E)` and
  `∀ x ∈ H, ∀ m : ℕ, m.Coprime p → x ^ m = 1 → x = 1`, the conjunction of
  - `(∀ z : Eˣ, Even (normalizedUnitOrder F (.ofMul (Units.map (Algebra.norm F : E →* F) z)))) →
    H.relIndex (normIntegerUnits F E) = Nat.card 𝓀[F] ^ 2 - 1`, and
  - `(∃ z : Eˣ, Odd (normalizedUnitOrder F (.ofMul (Units.map (Algebra.norm F : E →* F) z)))) →
    H.relIndex (normIntegerUnits F E) = Nat.card 𝓀[F] - 1`.

## Proofs

- `mem_range_integerUnitsMap_iff`: `normalizedUnitOrder_eq_zero_iff` turns the condition into
  `valuation K x = 1`. Images of integral units have valuation `1`
  (`valuation_integerUnitsMap`); conversely `integerUnitOfValuationEqOne` lifts `x`.
- `relIndex_normIntegerUnits_of_noTorsion`: inside the proof, `E` gets the local-field
  structure of `Langlands.LocalField.FiniteExtension` (`FiniteExtension.normedField`,
  `FiniteExtension.valuativeRel`, `FiniteExtension.isLocalField`), compatible with `F`
  (`spectralFiniteExtension_valuativeExtension`) and with continuous algebra map
  (`spectralFiniteExtension_algebraMap_continuous`). Then:
  1. `normIntegerUnits F E = (integerUnitsMap E).range`, by `mem_range_integerUnitsMap_iff` for
     `E` and `normalizedUnitOrder_norm_eq_zero_iff`.
  2. So `H.relIndex U` is the index of `H.comap (integerUnitsMap E)` in `𝒪[E]ˣ`
     (`Subgroup.index_comap`). This subgroup has no nontrivial element of order prime to `p`
     because `integerUnitsMap E` is injective (`integerUnitsMap_injective`).
  3. `index_eq_card_residueField_sub_one_of_noTorsion` for `E`, with `(p : 𝓀[E]) = 0` from
     `natCast_residueField_eq_zero`, gives the index `#𝓀[E] - 1`.
  4. `card_residueField_of_even` and `card_residueField_of_odd` give `#𝓀[E]`.

  The statement itself mentions no structure on `E`, so this choice does not appear in it.
