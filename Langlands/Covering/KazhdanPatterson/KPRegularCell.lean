import Langlands.Covering.KazhdanPatterson.KPFixedCentreRaySupport
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension

/-! # The power map on double cosets at diagonal reduction level -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands
open Conductor BaseChange Hecke.TestFunction
attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
local notation "v" => ValuativeRel.valuation F
local notation "G" => GeneralLinear (r + 1) F
local notation "J" => principalLevelSubgroup F r
local notation "B" => singletons (r + 1)
set_option quotPrecheck false in
local notation "I" => (B).leviCongruenceOpenSubgroup F
local notation "T" => Fin (r + 1) → Fˣ

/-- The diagonal double coset at the inverse image of the diagonal subgroup in reduction. -/
def kpRegularCell (a : T) : Set G := doubleCosetSet I (diagonalUnits a)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem diag_val (u : T) (hu : diagonalUnits u ∈ J 0) : ∀ i, v (u i : F) = 1 := by
  rw [principalLevelSubgroup_zero, Conductor.mem_integralSubgroup, ← GeneralLinearGroup.mem_integralSubgroup] at hu
  exact fun i => (mem_unitGroup_iff_valuation _).mp ((diagonalUnits_mem_integralSubgroup_iff u).mp hu i)

theorem kpRegularCell_diagonal_unit (u : T) (hu : ∀ i, v (u i : F) = 1) : diagonalUnits u ∈ I := by
  have h : diagonalUnits u ∈ J 0 := by
    rw [principalLevelSubgroup_zero, Conductor.mem_integralSubgroup, ← GeneralLinearGroup.mem_integralSubgroup]
    exact (diagonalUnits_mem_integralSubgroup_iff u).mpr fun i => (mem_unitGroup_iff_valuation _).mpr (hu i)
  exact ((B).mem_leviCongruenceSubgroup_iff F _).mpr ⟨_, ⟨h,
    ⟨singletonLevi F u, leviEmbedding_singletonLevi_eq_diagonalUnits u⟩⟩, 1, one_mem _, by simp⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem diag_of_levi {x : G} (hx : x ∈ (B).leviSubgroup F) :
    ∃ b : T, x = diagonalUnits b := by
  obtain ⟨b, hb⟩ := exists_diagonal_of_mem_singletons_leviSubgroup F hx
  exact ⟨b, Units.ext (by rw [diagonalUnits_val]; exact hb)⟩

/-- A strict cell consists exactly of conjugates by the level of diagonals
with the prescribed ordered valuations. -/
theorem mem_kpRegularCell_iff {a : T} (ha : StrictMono (fun i => v (a i : F))) {x : G} :
    x ∈ kpRegularCell a ↔ ∃ k ∈ I, ∃ b : T, (∀ i, v (b i : F) = v (a i : F)) ∧
      k⁻¹ * diagonalUnits b * k = x := by
  rw [kpRegularCell, mem_doubleCosetSet]
  constructor
  · rintro ⟨l, hl, w, hw, rfl⟩
    obtain ⟨m, hm, j, hj, he⟩ := ((B).mem_leviCongruenceSubgroup_iff F (w * l)).mp ((I).mul_mem hw hl)
    obtain ⟨u, rfl⟩ := diag_of_levi hm.2
    have hv (i) : v ((a * u) i : F) = v (a i : F) := by
      rw [Pi.mul_apply, Units.val_mul, map_mul, diag_val u hm.1, mul_one]
    have hau : StrictMono (fun i => v ((a * u) i : F)) := fun i j h => by simpa only [hv] using ha h
    have hx : diagonalUnits (a * u) * j ∈ DoubleCoset.doubleCoset ((B).blockScalar F (a * u))
        (J 1 : Set G) (J 1 : Set G) := by
      have hd : (B).blockScalar F (a * u) = diagonalUnits (a * u) := by
        apply Units.ext
        ext s t
        rw [singletons_blockScalar_apply, diagonalUnits_val, Matrix.diagonal_apply]
      exact DoubleCoset.mem_doubleCoset.mpr ⟨1, one_mem _, j, hj, by rw [hd, one_mul]⟩
    obtain ⟨i, hi, b, _, hb, hi'⟩ := kp_exists_diagonal_of_mem_principal_ray _ hau Nat.one_pos hx
    refine ⟨i * l⁻¹, (I).mul_mem ((B).principalLevel_le_leviCongruenceSubgroup F hi) ((I).inv_mem hl), b,
      fun t => (hb t).trans (hv t), ?_⟩
    rw [show (i * l⁻¹)⁻¹ * diagonalUnits b * (i * l⁻¹) = l * (i⁻¹ * diagonalUnits b * i) * l⁻¹ by group,
      hi', map_mul, mul_assoc (diagonalUnits a), ← he]
    group
  · rintro ⟨k, hk, b, hb, rfl⟩
    have hm : diagonalUnits (a⁻¹ * b) ∈ I := by
      apply kpRegularCell_diagonal_unit
      intro i
      rw [Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
        hb, inv_mul_cancel₀ (valuation_pos v (a i)).ne']
    refine ⟨_, (I).inv_mem hk, _, (I).mul_mem hm hk, ?_⟩
    rw [map_mul, map_inv]
    group

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem strict_pow {a : T} (ha : StrictMono (fun i => v (a i : F))) (hn : 0 < n) :
    StrictMono (fun i => v ((a ^ n) i : F)) := by
  intro i j hij
  simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
  exact pow_lt_pow_left₀ (ha hij) zero_le hn.ne'

/-- Taking a positive power pulls the cell of the powered tuple back to
the original cell, even when the field contains roots of unity. -/
theorem pow_mem_kpRegularCell_iff {a : T} (ha : StrictMono (fun i => v (a i : F)))
    (hn : 0 < n) {x : G} : x ^ n ∈ kpRegularCell (a ^ n) ↔ x ∈ kpRegularCell a := by
  rw [mem_kpRegularCell_iff (strict_pow ha hn), mem_kpRegularCell_iff ha]
  constructor
  · rintro ⟨k, hk, b, hb, he⟩
    let y := k * x * k⁻¹
    have hy : y ^ n = diagonalUnits b := by
      rw [show y ^ n = k * x ^ n * k⁻¹ from conj_pow, ← he]
      group
    have hi : Function.Injective b := by
      intro i j hij
      apply (strict_pow ha hn).injective
      simp only [← hb, hij]
    have hm : y ∈ (B).leviSubgroup F := by
      rw [← kp_glCentralizer_diagonalUnits b hi, glCentralizer_eq_centralizer,
        Subgroup.mem_centralizer_singleton_iff, ← hy]
      exact (Commute.refl y).pow_right n
    obtain ⟨d, hd⟩ := diag_of_levi hm
    rw [hd, ← map_pow] at hy
    have hdb : d ^ n = b := diagonalUnits_injective hy
    refine ⟨k, hk, d, fun i => ?_, by rw [← hd]; unfold y; group⟩
    have hv := hb i
    rw [← hdb] at hv
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow] at hv
    rcases lt_trichotomy (v (d i : F)) (v (a i : F)) with h|h|h
    · exact False.elim ((pow_lt_pow_left₀ h zero_le hn.ne').ne hv)
    · exact h
    · exact False.elim ((pow_lt_pow_left₀ h zero_le hn.ne').ne hv.symm)
  · rintro ⟨k, hk, b, hb, rfl⟩
    refine ⟨k, hk, b ^ n, fun i => ?_, ?_⟩
    · simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow, hb]
    · rw [map_pow]
      simpa only [inv_inv] using (conj_pow (a := k⁻¹) (b := diagonalUnits b) (i := n)).symm

theorem kpRegularCell_regular {a : T} (ha : StrictMono (fun i => v (a i : F)))
    {x : G} (hx : x ∈ kpRegularCell a) : IsRegularSemisimple x := by
  obtain ⟨k, _, b, hb, rfl⟩ := (mem_kpRegularCell_iff ha).mp hx
  apply BaseChange.isRegularSemisimple_conj
  apply (kp_isRegularSemisimple_diagonalUnits_iff b).mpr
  intro i j he
  apply ha.injective
  simp only [← hb, he]

end Langlands.KazhdanPatterson
