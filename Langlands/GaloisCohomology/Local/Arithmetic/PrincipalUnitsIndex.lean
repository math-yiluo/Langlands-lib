import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Mathlib.FieldTheory.Finite.Basic

/-!
# Subgroups of `𝒪[K]ˣ` of index prime to `p` without torsion prime to `p`

For a nonarchimedean local field `K` with residue field `𝓀[K]` of characteristic `p` and
`q = #𝓀[K]` elements, the principal units `U¹ = 1 + 𝓂[K]` (`integerCongruenceUnits K 𝓂[K]`) have
index `q - 1` in `𝒪[K]ˣ`, and every element of `U¹` is an `n`-th power of an element of `U¹` for
`n` prime to `p` (Hensel's lemma). Consequently `U¹` is the only subgroup `H` of `𝒪[K]ˣ` whose
index is prime to `p` and which has no nontrivial element of order prime to `p`: `U¹ ⊆ H` since
`U¹` is `[𝒪[K]ˣ : H]`-divisible, and `H ⊆ U¹` since `h^{q-1} ∈ U¹` for every unit `h`.
-/

noncomputable section

namespace Langlands.GaloisCohomology.Local

open ValuativeRel IsLocalRing

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- A natural number which is nonzero in the residue field is a unit of `𝒪[K]`. -/
theorem isUnit_natCast_integer_of_residue_ne_zero {n : ℕ} (hn : (n : 𝓀[K]) ≠ 0) :
    IsUnit (n : 𝒪[K]) := by
  by_contra h
  apply hn
  rw [← map_natCast (IsLocalRing.residue 𝒪[K]) n, IsLocalRing.residue_eq_zero_iff]
  exact (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 h)

/-- **Roots of principal units.** For `n` nonzero in the residue field, every principal unit is
the `n`-th power of a principal unit (Hensel's lemma). -/
theorem exists_pow_eq_of_mem_integerCongruenceUnits {n : ℕ} (hn : (n : 𝓀[K]) ≠ 0)
    {w : 𝒪[K]ˣ} (hw : w ∈ integerCongruenceUnits K 𝓂[K]) :
    ∃ v ∈ integerCongruenceUnits K 𝓂[K], v ^ n = w := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  obtain ⟨u, hu⟩ := isUnit_natCast_integer_of_residue_ne_zero hn
  rw [mem_integerCongruenceUnits_iff] at hw
  obtain ⟨c, hc⟩ : ∃ c : 𝒪[K], c = ((w : 𝒪[K]) - 1) * ((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ 2 := ⟨_, rfl⟩
  have hcm : c ∈ 𝓂[K] := hc ▸ (𝓂[K]).mul_mem_right _ hw
  have := isAdicComplete_integer K
  obtain ⟨z, hz⟩ := ClassFieldTheory.Global.exists_one_add_mul_mul_pow_eq 𝓂[K] n hn0 c hcm 1
  have hnc : (n : 𝒪[K]) ^ 2 * c = (w : 𝒪[K]) - 1 := by
    rw [hc, ← hu]
    calc (u : 𝒪[K]) ^ 2 * (((w : 𝒪[K]) - 1) * ((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ 2)
        = ((w : 𝒪[K]) - 1) * ((u : 𝒪[K]) * ((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K])) ^ 2 := by ring
      _ = (w : 𝒪[K]) - 1 := by rw [Units.mul_inv, one_pow, mul_one]
  have hw' : (1 + (n : 𝒪[K]) * c * z) ^ n = w := by
    rw [hz, mul_one, hnc, add_sub_cancel]
  have hunit : IsUnit (1 + (n : 𝒪[K]) * c * z) := (isUnit_pow_iff hn0).mp (hw' ▸ w.isUnit)
  refine ⟨hunit.unit, ?_, Units.ext (by simpa using hw')⟩
  rw [mem_integerCongruenceUnits_iff, IsUnit.unit_spec, add_sub_cancel_left]
  exact (𝓂[K]).mul_mem_right _ ((𝓂[K]).mul_mem_left _ hcm)

/-- The principal units are the kernel of the reduction `𝒪[K]ˣ → 𝓀[K]ˣ`. -/
theorem integerCongruenceUnits_maximalIdeal_eq_ker :
    integerCongruenceUnits K 𝓂[K] = (Units.map (IsLocalRing.residue 𝒪[K]).toMonoidHom).ker :=
  rfl

/-- **Fermat's little theorem for units.** For every unit `x` of `𝒪[K]`, `x ^ (q - 1)` is a
principal unit, where `q = #𝓀[K]`. -/
theorem pow_card_sub_one_mem_integerCongruenceUnits (x : 𝒪[K]ˣ) :
    x ^ (Nat.card 𝓀[K] - 1) ∈ integerCongruenceUnits K 𝓂[K] := by
  rw [integerCongruenceUnits_maximalIdeal_eq_ker, MonoidHom.mem_ker, map_pow,
    ← Nat.card_units]
  exact pow_card_eq_one'

/-- The principal units have index `q - 1` in `𝒪[K]ˣ`, where `q = #𝓀[K]`. -/
theorem index_integerCongruenceUnits_maximalIdeal :
    (integerCongruenceUnits K 𝓂[K]).index = Nat.card 𝓀[K] - 1 := by
  rw [integerCongruenceUnits_maximalIdeal_eq_ker, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _
      (IsLocalRing.surjective_units_map_of_local_ringHom _ IsLocalRing.residue_surjective
        inferInstance),
    Subgroup.card_top, Nat.card_units]

/-- The cardinality `q` of the residue field vanishes in the residue field. -/
theorem natCast_card_residueField : (Nat.card 𝓀[K] : 𝓀[K]) = 0 := by
  have := Fintype.ofFinite 𝓀[K]
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.cast_card_eq_zero _

/-- `q - 1` is nonzero in the residue field, where `q = #𝓀[K]`. -/
theorem natCast_card_residueField_sub_one_ne_zero : ((Nat.card 𝓀[K] - 1 : ℕ) : 𝓀[K]) ≠ 0 := by
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'), natCast_card_residueField,
    Nat.cast_one, zero_sub, neg_ne_zero]
  exact one_ne_zero

/-- **Subgroups of `𝒪[K]ˣ` of index prime to `p` without torsion prime to `p`.** Let `p` be the
residue characteristic of `K`. A subgroup `H` of `𝒪[K]ˣ` whose index is prime to `p` and which has
no nontrivial element of order prime to `p` is the group of principal units. -/
theorem eq_integerCongruenceUnits_of_noTorsion {p : ℕ} (hp : p.Prime) (hpK : (p : 𝓀[K]) = 0)
    (H : Subgroup 𝒪[K]ˣ) (hidx : ¬ p ∣ H.index)
    (htor : ∀ x ∈ H, ∀ m : ℕ, m.Coprime p → x ^ m = 1 → x = 1) :
    H = integerCongruenceUnits K 𝓂[K] := by
  have : CharP 𝓀[K] p := (CharP.charP_iff_prime_eq_zero hp).2 hpK
  have hcast : ∀ m : ℕ, (m : 𝓀[K]) ≠ 0 ↔ m.Coprime p := fun m => by
    rw [Ne, CharP.cast_eq_zero_iff 𝓀[K] p, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  have hU1H : integerCongruenceUnits K 𝓂[K] ≤ H := by
    intro w hw
    obtain ⟨v, -, rfl⟩ := exists_pow_eq_of_mem_integerCongruenceUnits
      ((hcast H.index).2 ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hidx))) hw
    exact H.pow_index_mem v
  refine le_antisymm (fun h hh => ?_) hU1H
  obtain ⟨y, hy, hyh⟩ := exists_pow_eq_of_mem_integerCongruenceUnits
    natCast_card_residueField_sub_one_ne_zero (pow_card_sub_one_mem_integerCongruenceUnits h)
  have hmem : h * y⁻¹ ∈ H := H.mul_mem hh (H.inv_mem (hU1H hy))
  have h1 : (h * y⁻¹) ^ (Nat.card 𝓀[K] - 1) = 1 := by
    rw [mul_pow, inv_pow, hyh, mul_inv_cancel]
  have h2 := htor _ hmem _ ((hcast _).1 natCast_card_residueField_sub_one_ne_zero) h1
  rw [mul_inv_eq_one] at h2
  rw [h2]
  exact hy

/-- **The index of a subgroup of `𝒪[K]ˣ` without torsion prime to `p`.** Let `p` be the residue
characteristic of `K` and `q = #𝓀[K]`. A subgroup of `𝒪[K]ˣ` whose index is prime to `p` and
which has no nontrivial element of order prime to `p` has index `q - 1`. -/
theorem index_eq_card_residueField_sub_one_of_noTorsion {p : ℕ} (hp : p.Prime)
    (hpK : (p : 𝓀[K]) = 0) (H : Subgroup 𝒪[K]ˣ) (hidx : ¬ p ∣ H.index)
    (htor : ∀ x ∈ H, ∀ m : ℕ, m.Coprime p → x ^ m = 1 → x = 1) :
    H.index = Nat.card 𝓀[K] - 1 := by
  rw [eq_integerCongruenceUnits_of_noTorsion hp hpK H hidx htor,
    index_integerCongruenceUnits_maximalIdeal]

end Langlands.GaloisCohomology.Local
