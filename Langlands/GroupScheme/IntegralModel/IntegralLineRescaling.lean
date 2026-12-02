import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Rescaling vectors of a line to generators of an integral structure -/

noncomputable section

namespace Langlands.GroupScheme.IntegralModel.IntegralLineRescaling

variable {A E V : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field E] [Algebra A E] [IsFractionRing A E]
  [AddCommGroup V] [Module E V] [Module A V] [IsScalarTower A E V]

omit [IsDomain A] [IsDiscreteValuationRing A] in
/-- An integral power of the image of a uniformizer is integral exactly when the exponent is
nonnegative. -/
theorem zpow_mem_range_iff {ϖ : A} (hϖ : Irreducible ϖ) (k : ℤ) :
    algebraMap A E ϖ ^ k ∈ Set.range (algebraMap A E) ↔ 0 ≤ k := by
  have hϖ0 : algebraMap A E ϖ ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact hϖ.ne_zero
  constructor
  · intro h
    by_contra hk
    obtain ⟨a, ha⟩ := h
    obtain ⟨n, hn⟩ : ∃ n : ℕ, -k - 1 = n := ⟨(-k - 1).toNat, by omega⟩
    have hinv : algebraMap A E (a * ϖ ^ n) * algebraMap A E ϖ = 1 := by
      rw [map_mul, ha, map_pow, ← zpow_natCast, ← hn, mul_assoc, ← zpow_add_one₀ hϖ0,
        ← zpow_add₀ hϖ0]
      have : k + (-k - 1 + 1) = 0 := by ring
      rw [this, zpow_zero]
    have hA : a * ϖ ^ n * ϖ = 1 := by
      apply IsFractionRing.injective A E
      rw [map_mul, map_one]
      exact hinv
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one_right (a * ϖ ^ n) hA)
  · intro hk
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact ⟨ϖ ^ n, by rw [map_pow, zpow_natCast]⟩

variable {Λ : Submodule A V}

omit [IsDomain A] [IsDiscreteValuationRing A] [IsScalarTower A E V] in
/-- If the integral multiples of `x` are exactly its multiples lying in `Λ`, then
`ϖ^{-m} • (u ϖ^n) • x` lies in `Λ` exactly when `m ≤ n`. -/
theorem zpow_smul_mem_iff {ϖ : A} (hϖ : Irreducible ϖ) {x : V}
    (hx : ∀ c : E, c • x ∈ Λ ↔ c ∈ Set.range (algebraMap A E)) (u : Aˣ) (n m : ℤ) :
    algebraMap A E ϖ ^ (-m) • (((u : A) • algebraMap A E ϖ ^ n) • x) ∈ Λ ↔ m ≤ n := by
  have hϖ0 : algebraMap A E ϖ ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact hϖ.ne_zero
  rw [smul_smul, hx]
  have heq : algebraMap A E ϖ ^ (-m) * ((u : A) • algebraMap A E ϖ ^ n) =
      algebraMap A E (u : A) * algebraMap A E ϖ ^ (n - m) := by
    rw [Algebra.smul_def, sub_eq_add_neg, zpow_add₀ hϖ0]
    ring
  rw [heq]
  constructor
  · rintro ⟨a, ha⟩
    have hr : algebraMap A E ϖ ^ (n - m) ∈ Set.range (algebraMap A E) := by
      refine ⟨((u⁻¹ : Aˣ) : A) * a, ?_⟩
      rw [map_mul, ha, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    have := (zpow_mem_range_iff hϖ (n - m)).mp hr
    omega
  · intro h
    obtain ⟨a, ha⟩ := (zpow_mem_range_iff (E := E) hϖ (n - m)).mpr (sub_nonneg.mpr h)
    exact ⟨(u : A) * a, by rw [map_mul, ha]⟩

/-- A nonzero multiple `v = d • x` of a vector `x` whose integral multiples are exactly its
multiples in `Λ` can be rescaled by a power of the uniformizer to a unit multiple of `x`, and
the exponent is determined by the multiples of `v` lying in `Λ`. -/
theorem exists_zpow_smul_eq {ϖ : A} (hϖ : Irreducible ϖ) {x v : V}
    (hx : ∀ c : E, c • x ∈ Λ ↔ c ∈ Set.range (algebraMap A E)) {d : E} (hd : d ≠ 0)
    (hv : v = d • x) :
    ∃ (n : ℤ) (u : Aˣ), algebraMap A E ϖ ^ (-n) • v = (u : A) • x ∧
      ∀ m : ℤ, (algebraMap A E ϖ ^ (-m) • v ∈ Λ ↔ m ≤ n) := by
  have hϖ0 : algebraMap A E ϖ ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact hϖ.ne_zero
  obtain ⟨n, u, hdu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ hd
  have hv' : v = ((u : A) • algebraMap A E ϖ ^ n) • x := by
    rw [hv, hdu, Units.smul_def]
  refine ⟨n, u, ?_, fun m => ?_⟩
  · rw [hv', smul_smul, Algebra.smul_def, ← mul_assoc, mul_comm _ (algebraMap A E (u : A)),
      mul_assoc, ← zpow_add₀ hϖ0, neg_add_cancel, zpow_zero, mul_one, algebraMap_smul]
  · rw [hv']
    exact zpow_smul_mem_iff hϖ hx u n m

/-- Two exponents with the same membership pattern coincide. -/
theorem eq_of_forall_le_iff {n n' : ℤ} (h : ∀ m : ℤ, m ≤ n ↔ m ≤ n') : n = n' :=
  le_antisymm ((h n).mp le_rfl) ((h n').mpr le_rfl)

/-- In a line, a nonzero vector is a nonzero multiple of any other nonzero vector. -/
theorem exists_smul_eq_of_finrank_eq_one {W : Submodule E V} (hW : Module.finrank E W = 1)
    {x v : V} (hx : x ∈ W) (hx0 : x ≠ 0) (hv : v ∈ W) (hv0 : v ≠ 0) :
    ∃ d : E, d ≠ 0 ∧ v = d • x := by
  have hx0' : (⟨x, hx⟩ : W) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨d, hd⟩ := (finrank_eq_one_iff_of_nonzero' (⟨x, hx⟩ : W) hx0').mp hW ⟨v, hv⟩
  have hd' : d • x = v := congrArg Subtype.val hd
  refine ⟨d, ?_, hd'.symm⟩
  rintro rfl
  rw [zero_smul] at hd'
  exact hv0 hd'.symm

end Langlands.GroupScheme.IntegralModel.IntegralLineRescaling
