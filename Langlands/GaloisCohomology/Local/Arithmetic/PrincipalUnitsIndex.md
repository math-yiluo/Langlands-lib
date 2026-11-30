# Subgroups of `𝒪[K]ˣ` of index prime to `p` without torsion prime to `p`

Module `Langlands.GaloisCohomology.Local.Arithmetic.PrincipalUnitsIndex`, namespace
`Langlands.GaloisCohomology.Local`.

## Content

Let `K` be a nonarchimedean local field (`IsNonarchimedeanLocalField K`) with valuation ring
`𝒪[K]`, maximal ideal `𝓂[K]` and residue field `𝓀[K]` of characteristic `p` with
`q = Nat.card 𝓀[K]` elements. The principal units `U¹ = 1 + 𝓂[K]` are
`integerCongruenceUnits K 𝓂[K]`, the kernel of the reduction `𝒪[K]ˣ → 𝓀[K]ˣ`.

The main theorem `index_eq_card_residueField_sub_one_of_noTorsion` states: if `H ≤ 𝒪[K]ˣ` has
index prime to `p` and no nontrivial element of order prime to `p`, then `[𝒪[K]ˣ : H] = q - 1`.
In fact `H = U¹` (`eq_integerCongruenceUnits_of_noTorsion`).

### Mathematical origin

These are standard facts on the unit group of a local field: `𝒪[K]ˣ / U¹ ≅ 𝓀[K]ˣ` has order
`q - 1`, and for `n` prime to `p` every element of `U¹` is the `n`-th power of an element of
`U¹` (Hensel's lemma). Then `U¹ ⊆ H` because `U¹` is `[𝒪[K]ˣ : H]`-divisible
and `u ^ [𝒪[K]ˣ : H] ∈ H` for every unit `u`. Conversely, for `h ∈ H`, `h ^ (q - 1) ∈ U¹`, so
`h ^ (q - 1) = y ^ (q - 1)` for some `y ∈ U¹ ⊆ H`. Then `h y⁻¹ ∈ H` has order dividing `q - 1`,
which is prime to `p`, so `h = y ∈ U¹`.

## Declarations

- `isUnit_natCast_integer_of_residue_ne_zero`: if `(n : 𝓀[K]) ≠ 0`, then `(n : 𝒪[K])` is a
  unit.
- `exists_pow_eq_of_mem_integerCongruenceUnits`: if `(n : 𝓀[K]) ≠ 0` and `w ∈ U¹`, there is
  `v ∈ U¹` with `v ^ n = w`.
- `integerCongruenceUnits_maximalIdeal_eq_ker`: `U¹` is the kernel of
  `Units.map (IsLocalRing.residue 𝒪[K])` (by definition).
- `pow_card_sub_one_mem_integerCongruenceUnits`: `x ^ (q - 1) ∈ U¹` for every `x : 𝒪[K]ˣ`.
- `index_integerCongruenceUnits_maximalIdeal`: `U¹.index = q - 1`.
- `natCast_card_residueField`: `(q : 𝓀[K]) = 0`.
- `natCast_card_residueField_sub_one_ne_zero`: `((q - 1 : ℕ) : 𝓀[K]) ≠ 0`.
- `eq_integerCongruenceUnits_of_noTorsion`: for a prime `p` with `(p : 𝓀[K]) = 0` and
  `H : Subgroup 𝒪[K]ˣ` with `¬ p ∣ H.index` and
  `∀ x ∈ H, ∀ m : ℕ, m.Coprime p → x ^ m = 1 → x = 1`, `H = U¹`.
- `index_eq_card_residueField_sub_one_of_noTorsion`: under the same hypotheses,
  `H.index = q - 1`.

## Proofs

- `exists_pow_eq_of_mem_integerCongruenceUnits`. Write `n u = 1` in `𝒪[K]` and
  `c = (w - 1) u²`, which lies in `𝓂[K]`. Since `𝒪[K]` is `𝓂[K]`-adically complete
  (`isAdicComplete_integer`), `ClassFieldTheory.Global.exists_one_add_mul_mul_pow_eq` gives `z`
  with `(1 + n c z) ^ n = 1 + n² c = w`. The root `1 + n c z` is a unit (a power of it is), and
  it lies in `U¹` because `n c z ∈ 𝓂[K]`.
- `pow_card_sub_one_mem_integerCongruenceUnits` is `pow_card_eq_one'` in `𝓀[K]ˣ`, of order
  `q - 1` (`Nat.card_units`).
- `index_integerCongruenceUnits_maximalIdeal`. The index of a kernel is the order of the range
  (`Subgroup.index_ker`). The reduction on units is surjective
  (`IsLocalRing.surjective_units_map_of_local_ringHom`), so the range has `#𝓀[K]ˣ = q - 1`
  elements.
- `natCast_card_residueField` is `FiniteField.cast_card_eq_zero`. Then
  `natCast_card_residueField_sub_one_ne_zero` follows since `q - 1 = -1` in `𝓀[K]`.
- `eq_integerCongruenceUnits_of_noTorsion` follows the argument above. `CharP 𝓀[K] p` turns
  "nonzero in `𝓀[K]`" into "coprime to `p`". The inclusion `U¹ ≤ H` uses
  `exists_pow_eq_of_mem_integerCongruenceUnits` with `n = H.index` and `H.pow_index_mem`. The
  inclusion `H ≤ U¹` uses it with `n = q - 1`, together with the no-torsion hypothesis for
  `h y⁻¹`.
- `index_eq_card_residueField_sub_one_of_noTorsion` rewrites with the two previous results.
