# Orders of norms, ramification and residue fields of Galois extensions of local fields

Module `Langlands.ClassFieldTheory.Local.GaloisNormOrder`, namespace
`Langlands.ClassFieldTheory.Local`.

## Content

Let `L/K` be a finite extension of nonarchimedean local fields with compatible valuative
relations (`ValuativeExtension K L`, `FiniteDimensional K L`). Write `v_K`, `v_L` for the
normalized orders `normalizedUnitOrder` (so `v_L` of a uniformizer is `1`) and
`e = localRamificationFactor K L` for the ramification factor, the order in `L` of a
uniformizer of `K`; then `v_L(a) = e · v_K(a)` for `a ∈ Kˣ` (`normalizedUnitOrder_map`).

For `L/K` Galois, the module proves

```text
e · v_K(N_{L/K}(x)) = [L : K] · v_L(x)      (x ∈ Lˣ).
```

For a separable quadratic extension this reads `e · v_K(N x) = 2 v_L(x)`. With `f` the residue
degree and `e f = 2` (`localRamificationFactor_mul_residueDegree`, which needs the algebra map
`K → L` to be continuous), the parity of the orders of norms decides the two cases:

- if `v_K(N z)` is even for every `z ∈ Lˣ`, then `e = 1` and `#𝓀[L] = #𝓀[K]²`
  (`L/K` unramified);
- if `v_K(N z)` is odd for some `z ∈ Lˣ`, then `e = 2` and `#𝓀[L] = #𝓀[K]` (`L/K` ramified).

These hypotheses are the conditions `IsUnramifiedLocalQuadratic` and `IsRamifiedLocalQuadratic`
of the module `Langlands.Geometry.Building.SU3Regression.RootsAndBuilding`, written with
`normalizedUnitOrder` instead of `Plancherel.fieldOrderUnits`.

### Mathematical origin

The formula is the standard relation between the norm and the valuations in a Galois extension
of local fields: `N_{L/K}(x)` is the product of
the Galois conjugates of `x`, which all have the valuation of `x`, so
`v_L(N x) = [L : K] v_L(x)`, and `v_L = e v_K` on `K`.

## Declarations

- `discreteLocalValuation_algEquiv_apply`: for `σ : L ≃ₐ[K] L`,
  `discreteLocalValuation L (σ x) = discreteLocalValuation L x`.
- `normalizedUnitOrder_algebraMap_norm` (`L/K` Galois): `v_L(N x) = [L : K] · v_L(x)`, with
  `N x` viewed in `L`.
- `localRamificationFactor_mul_normalizedUnitOrder_norm` (`L/K` Galois):
  `e · v_K(N x) = [L : K] · v_L(x)`.
- `natCast_residueField_eq_zero`: if `(p : 𝓀[K]) = 0`, then `(p : 𝓀[L]) = 0`.

For `Algebra.IsQuadraticExtension K L` and `Algebra.IsSeparable K L`:

- `localRamificationFactor_mul_normalizedUnitOrder_norm_quadratic`:
  `e · v_K(N x) = 2 · v_L(x)`.
- `normalizedUnitOrder_norm_eq_zero_iff`: `v_K(N x) = 0 ↔ v_L(x) = 0`.
- `localRamificationFactor_dvd_two`: `e ∣ 2`.
- `localRamificationFactor_eq_one_of_even`: if `v_K(N z)` is even for every `z ∈ Lˣ`, `e = 1`.
- `localRamificationFactor_eq_two_of_odd`: if `v_K(N z)` is odd for some `z ∈ Lˣ`, `e = 2`.
- `card_residueField_of_even` (`hcont : Continuous (algebraMap K L)`): if `v_K(N z)` is even
  for every `z`, `Nat.card 𝓀[L] = Nat.card 𝓀[K] ^ 2`.
- `card_residueField_of_odd` (`hcont`): if `v_K(N z)` is odd for some `z`,
  `Nat.card 𝓀[L] = Nat.card 𝓀[K]`.

## Proofs

- `discreteLocalValuation_algEquiv_apply`: `GaloisCohomology.Local.valuation_algEquiv_apply`
  gives the equality for the valuation of `L`, which is equivalent to the normalized one
  (`Valuation.vle_iff_le`).
- `normalizedUnitOrder_algebraMap_norm`: `Algebra.norm_eq_prod_automorphisms` writes the norm
  as the product of the conjugates `σ x`. After applying `discreteLocalValuation L` to the
  product, every factor equals `discreteLocalValuation L x` by
  `discreteLocalValuation_algEquiv_apply`. There are `[L : K]` factors
  (`IsGalois.card_aut_eq_finrank`), so the valuation of the norm is the `[L : K]`-th power of
  this common value. The statement is read off through `discreteLocalValuation_of_unit`.
- `localRamificationFactor_mul_normalizedUnitOrder_norm`: `normalizedUnitOrder_map` and the
  previous lemma.
- `natCast_residueField_eq_zero`: apply `algebraMap 𝓀[K] 𝓀[L]`.
- The quadratic case uses `[L : K] = 2` (`Algebra.IsQuadraticExtension.finrank_eq_two`); a
  separable quadratic extension is Galois. `normalizedUnitOrder_norm_eq_zero_iff` uses `e > 0`
  (`localRamificationFactor_pos`).
- `localRamificationFactor_dvd_two`, `localRamificationFactor_eq_one_of_even`: apply the formula
  to a uniformizer `localUniformizer L`, of order `1`. Then `e · v_K(N ϖ) = 2`; if `v_K(N ϖ) = 2k`
  then `e k = 1`, so `e = 1`.
- `localRamificationFactor_eq_two_of_odd`: `e ∈ {1, 2}`; for `e = 1` the formula makes every
  `v_K(N z) = 2 v_L(z)` even.
- `card_residueField_of_even`, `card_residueField_of_odd`: `e f = 2`
  (`localRamificationFactor_mul_residueDegree`) gives `f = 2`, resp. `f = 1`, and
  `#𝓀[L] = #𝓀[K] ^ f` (`localResidue_card`).
