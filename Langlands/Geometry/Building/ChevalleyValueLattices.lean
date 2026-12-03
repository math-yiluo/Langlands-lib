import Langlands.Geometry.Building.ChevalleyRootJumps
import Langlands.GroupScheme.Examples.SU3RootTowerJumps
import Langlands.FieldTheory.HenselianSeparableDepthLattice

/-! # The value lattices of finite separable root fields -/

noncomputable section

universe u v w

open Langlands.FieldTheory Langlands.GroupScheme.SU3Root

namespace Langlands.Geometry.Building

set_option autoImplicit false

variable {k : Type u} [Field k]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring)

section FiniteExtension

variable (L : Type w) [Field L] [Algebra k L] [Algebra.IsSeparable k L] [FiniteDimensional k L]

local notation "ω" => henselianSeparableAddValuation v hH L

include hv in
private theorem exists_valueLattice : ∃ c : ℝ, 0 < c ∧ realValueSet ω = valueLattice c := by
  obtain ⟨t, _, ht⟩ := henselianSeparableAddValuation_exists_base_value v hH L hv 1
  have hone : ∃ x : L, ω (algebraMap L L x) = ((1 : ℝ) : WithTop ℝ) :=
    ⟨algebraMap k L t, by simpa only [Algebra.algebraMap_self_apply, Int.cast_one] using ht⟩
  obtain ⟨c, hc, π, hπ, hvalues⟩ := exists_positive_base_generator L L ω (Module.finrank k L)
    Module.finrank_pos (fun x hx => by
      rw [Algebra.algebraMap_self_apply]
      exact henselianSeparableAddValuation_exists_lattice_value v hH L hx) hone
  simp only [Algebra.algebraMap_self_apply] at hπ hvalues
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hπ
    exact WithTop.top_ne_coe hπ
  refine ⟨c, hc, ?_⟩
  ext r
  constructor
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [AddValuation.map_zero] at hx
      exact WithTop.top_ne_coe hx
    obtain ⟨n, hn⟩ := hvalues x hx0
    exact ⟨n, WithTop.coe_injective (hn.symm.trans hx)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨π ^ n, omega_zpow ω hπ0 c hπ n⟩

/-- The positive generator of the prolonged value group of a finite separable field. -/
def henselianValueStep : ℝ := (exists_valueLattice hv hH L).choose

/-- The positive generator gives the exact attained value lattice. -/
theorem henselianValueStep_spec :
    0 < henselianValueStep hv hH L ∧ realValueSet ω = valueLattice (henselianValueStep hv hH L) :=
  (exists_valueLattice hv hH L).choose_spec

private theorem exists_ramificationIndex :
    ∃ e : ℕ, 0 < e ∧ (e : ℝ) * henselianValueStep hv hH L = 1 := by
  obtain ⟨t, _, ht⟩ := henselianSeparableAddValuation_exists_base_value v hH L hv 1
  have h1 : (1 : ℝ) ∈ realValueSet ω := ⟨algebraMap k L t, by simpa only [Int.cast_one] using ht⟩
  rw [(henselianValueStep_spec hv hH L).2] at h1
  obtain ⟨n, hn⟩ := h1
  change (n : ℝ) * henselianValueStep hv hH L = 1 at hn
  have hn' : 0 < n := by
    have hpos := pos_of_mul_pos_left
      (show 0 < (n : ℝ) * henselianValueStep hv hH L by rw [hn]; norm_num)
      (henselianValueStep_spec hv hH L).1.le
    exact_mod_cast hpos
  refine ⟨n.toNat, by omega, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn'.le]
  exact hn

/-- The index of the base value group in the extended value group. -/
def henselianRamificationIndex : ℕ := (exists_ramificationIndex hv hH L).choose

/-- The ramification index is the reciprocal of the extended value step. -/
theorem henselianRamificationIndex_spec : 0 < henselianRamificationIndex hv hH L ∧
    (henselianRamificationIndex hv hH L : ℝ) * henselianValueStep hv hH L = 1 :=
  (exists_ramificationIndex hv hH L).choose_spec

end FiniteExtension

section QuadraticTower

variable (E : Type v) (L : Type w) [Field E] [Field L]
  [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
  [Algebra.IsSeparable k E] [Algebra.IsSeparable k L]
  [FiniteDimensional k E] [FiniteDimensional k L]
  [Algebra.IsQuadraticExtension E L] [Algebra.IsSeparable E L]

local notation "ωE" => henselianSeparableAddValuation v hH E
local notation "ωL" => henselianSeparableAddValuation v hH L
local notation "cE" => henselianValueStep hv hH E
local notation "cL" => henselianValueStep hv hH L

omit [FiniteDimensional k L] [Algebra.IsQuadraticExtension E L] [Algebra.IsSeparable E L] in
/-- One common prolonged valuation measures both fields of the root-field tower. -/
theorem quadraticBaseValueSet_eq : quadraticBaseValueSet (E := E) ωL = valueLattice cE := by
  rw [← (henselianValueStep_spec hv hH E).2]
  ext r
  change (∃ x : E, ωL (algebraMap E L x) = (r : WithTop ℝ)) ↔
    ∃ x : E, ωE x = (r : WithTop ℝ)
  exact exists_congr fun x => by
    rw [← show IsScalarTower.toAlgHom k E L x = algebraMap E L x from rfl,
      henselianSeparableAddValuation_algHom v hH L]

/-- The relative index of the value lattices in a separable quadratic root-field step is
one or two, including when the base residue field is imperfect. -/
theorem exists_quadraticRootFieldRamificationIndex :
    ∃ e : ℕ, (e = 1 ∨ e = 2) ∧ cE = (e : ℝ) * cL := by
  have hE := henselianValueStep_spec hv hH E
  have hL := henselianValueStep_spec hv hH L
  have hcE : cE ∈ valueLattice cE := ⟨1, by simp⟩
  have hcL : cL ∈ valueLattice cL := ⟨1, by simp⟩
  rw [← quadraticBaseValueSet_eq hv hH E L] at hcE
  rw [← hL.2] at hcL
  obtain ⟨t, ht⟩ := hcL
  obtain ⟨x, hx⟩ := hcE
  have hEtoL : cE ∈ realValueSet ωL := ⟨algebraMap E L x, hx⟩
  rw [hL.2] at hEtoL
  obtain ⟨m, hm⟩ := hEtoL
  change (m : ℝ) * cL = cE at hm
  have hnorm : (2 * cL) ∈ quadraticBaseValueSet (E := E) ωL := by
    obtain ⟨a, ha⟩ := exists_algebraMap_eq_of_conjugation_eq E L
      (x := t * conjugation E L t) (by
        rw [map_mul, conjugation_involutive E L t, mul_comm])
    have hσ : ωL (conjugation E L t) = ωL t :=
      henselianSeparableAddValuation_invariant v hH L ((conjugation E L).restrictScalars k) t
    refine ⟨a, ?_⟩
    rw [ha, AddValuation.map_mul, hσ, ht, ← WithTop.coe_add, ← two_mul]
  rw [quadraticBaseValueSet_eq hv hH E L] at hnorm
  obtain ⟨n, hn⟩ := hnorm
  change (n : ℝ) * cE = 2 * cL at hn
  have hmn : n * m = 2 := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    apply mul_right_cancel₀ (ne_of_gt hL.1)
    rw [mul_assoc, hm, hn]
  have hmpos : 0 < m := by
    have hpos := pos_of_mul_pos_left (show 0 < (m : ℝ) * cL by rw [hm]; exact hE.1) hL.1.le
    exact_mod_cast hpos
  have hm12 : m = 1 ∨ m = 2 := by
    have hd : m ∣ (2 : ℤ) := ⟨n, by rw [mul_comm, hmn]⟩
    have hle := Int.le_of_dvd (by decide : 0 < (2 : ℤ)) hd
    omega
  rcases hm12 with rfl | rfl
  · exact ⟨1, Or.inl rfl, by simpa only [Int.cast_one, Nat.cast_one] using hm.symm⟩
  · exact ⟨2, Or.inr rfl, by simpa only [Int.cast_ofNat, Nat.cast_ofNat] using hm.symm⟩

end QuadraticTower

end Langlands.Geometry.Building
