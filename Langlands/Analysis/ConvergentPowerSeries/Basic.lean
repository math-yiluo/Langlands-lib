import Langlands.Analysis.ConvergentPowerSeries.Norm

/-!
# Convergent power series over `ℂ`

A formal power series over `ℂ` in finitely many variables is *convergent* if its weighted
`ℓ¹` norm is finite for some polyradius with positive entries. Convergent power series form a
`ℂ`-subalgebra of the formal power series ring; a convergent power series with nonzero constant
term has a convergent inverse, so this subalgebra is a local ring.
-/

open scoped ENNReal NNReal
open MvPowerSeries Finset

namespace Langlands.Analysis.ConvergentPowerSeries

variable {σ : Type*} [Fintype σ]

/-- A formal power series over `ℂ` is convergent if its weighted `ℓ¹` norm is finite for some
polyradius whose entries are all positive. -/
def IsConvergent (F : MvPowerSeries σ ℂ) : Prop :=
  ∃ r : σ → ℝ≥0, (∀ i, 0 < r i) ∧ pnorm r F ≠ ⊤

theorem IsConvergent.of_le {F : MvPowerSeries σ ℂ} {r : σ → ℝ≥0} (hr : ∀ i, 0 < r i)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hF : pnorm r F ≤ C) : IsConvergent F :=
  ⟨r, hr, ne_top_of_le_ne_top hC hF⟩

/-- Two convergent series have finite norms at a common polyradius. -/
theorem IsConvergent.exists_common {F G : MvPowerSeries σ ℂ} (hF : IsConvergent F)
    (hG : IsConvergent G) :
    ∃ r : σ → ℝ≥0, (∀ i, 0 < r i) ∧ pnorm r F ≠ ⊤ ∧ pnorm r G ≠ ⊤ := by
  obtain ⟨r, hr, hFr⟩ := hF
  obtain ⟨r', hr', hGr⟩ := hG
  refine ⟨r ⊓ r', fun i => lt_min (hr i) (hr' i), ?_, ?_⟩
  · exact ne_top_of_le_ne_top hFr (pnorm_mono inf_le_left F)
  · exact ne_top_of_le_ne_top hGr (pnorm_mono inf_le_right G)

theorem IsConvergent.add {F G : MvPowerSeries σ ℂ} (hF : IsConvergent F) (hG : IsConvergent G) :
    IsConvergent (F + G) := by
  obtain ⟨r, hr, hFr, hGr⟩ := hF.exists_common hG
  exact .of_le hr (ENNReal.add_ne_top.mpr ⟨hFr, hGr⟩) (pnorm_add_le r F G)

theorem IsConvergent.mul {F G : MvPowerSeries σ ℂ} (hF : IsConvergent F) (hG : IsConvergent G) :
    IsConvergent (F * G) := by
  obtain ⟨r, hr, hFr, hGr⟩ := hF.exists_common hG
  exact .of_le hr (ENNReal.mul_ne_top hFr hGr) (pnorm_mul_le r F G)

theorem IsConvergent.neg {F : MvPowerSeries σ ℂ} (hF : IsConvergent F) :
    IsConvergent (-F) := by
  obtain ⟨r, hr, hFr⟩ := hF
  exact ⟨r, hr, by rwa [pnorm_neg]⟩

theorem isConvergent_C (c : ℂ) : IsConvergent (C c : MvPowerSeries σ ℂ) :=
  ⟨fun _ => 1, fun _ => one_pos, by simp [pnorm_C]⟩

theorem isConvergent_X [DecidableEq σ] (i : σ) : IsConvergent (X i : MvPowerSeries σ ℂ) :=
  ⟨fun _ => 1, fun _ => one_pos, by simp [pnorm_X]⟩

/-- The convergent power series form a `ℂ`-subalgebra of the formal power series. -/
def convergentSubalgebra (σ : Type*) [Fintype σ] : Subalgebra ℂ (MvPowerSeries σ ℂ) where
  carrier := {F | IsConvergent F}
  mul_mem' := IsConvergent.mul
  add_mem' := IsConvergent.add
  algebraMap_mem' c := by
    simpa [MvPowerSeries.algebraMap_apply] using isConvergent_C (σ := σ) c

@[simp]
theorem mem_convergentSubalgebra {F : MvPowerSeries σ ℂ} :
    F ∈ convergentSubalgebra σ ↔ IsConvergent F :=
  Iff.rfl

theorem X_mem_convergentSubalgebra (i : σ) : (X i : MvPowerSeries σ ℂ) ∈ convergentSubalgebra σ := by
  classical
  exact isConvergent_X i

/-- If `pnorm r F` is finite and every monomial of `F` involves a variable of `S`, then
shrinking the radii of the variables of `S` by a factor `t ∈ (0, 1]` makes the norm of `F` as
small as desired. -/
theorem exists_pnorm_lt_of_coeff_eq_zero [DecidableEq σ] {r : σ → ℝ≥0} (S : Finset σ)
    {F : MvPowerSeries σ ℂ} (hFr : pnorm r F ≠ ⊤)
    (hF : ∀ d : σ →₀ ℕ, (∀ i ∈ S, d i = 0) → coeff d F = 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ t : ℝ≥0, 0 < t ∧ t ≤ 1 ∧ pnorm (fun i => if i ∈ S then t * r i else r i) F < ε := by
  obtain ⟨t, ht0, ht⟩ := ENNReal.exists_nnreal_pos_mul_lt hFr hε
  refine ⟨min t 1, lt_min ht0 one_pos, min_le_right _ _, ?_⟩
  refine lt_of_le_of_lt (pnorm_le_mul_of_coeff_eq_zero (min_le_right _ _) S
    (fun i => le_of_eq rfl) hF) (lt_of_le_of_lt ?_ ht)
  gcongr
  exact_mod_cast min_le_left _ _

/-- The geometric series bound: if `B` has no constant term and `pnorm r B < 1`, then
`pnorm r (1 - B)⁻¹ ≤ (1 - pnorm r B)⁻¹`. -/
theorem pnorm_inv_one_sub_le {r : σ → ℝ≥0} {B : MvPowerSeries σ ℂ} (hB : constantCoeff B = 0) :
    pnorm r (1 - B)⁻¹ ≤ (1 - pnorm r B)⁻¹ := by
  have h1B : constantCoeff (1 - B) ≠ 0 := by simp [hB]
  refine pnorm_le_of_forall_coeff_eq (fun d => d.degree)
    (fun N => ∑ j ∈ range N, B ^ j) (fun N d hd => ?_) (fun N => ?_)
  · have hS : (∑ j ∈ range N, B ^ j) = (1 - B)⁻¹ * (1 - B ^ N) := by
      rw [← mul_neg_geom_sum, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ h1B, one_mul]
    rw [hS, coeff_mul_left_one_sub_of_lt_order]
    exact lt_of_lt_of_le (by exact_mod_cast hd) (le_order_pow_of_constantCoeff_eq_zero N hB)
  · calc pnorm r (∑ j ∈ range N, B ^ j) ≤ ∑ j ∈ range N, pnorm r (B ^ j) := pnorm_sum_le _ _ _
      _ ≤ ∑ j ∈ range N, pnorm r B ^ j := Finset.sum_le_sum fun j _ => pnorm_pow_le r B j
      _ ≤ ∑' j, pnorm r B ^ j := ENNReal.sum_le_tsum _
      _ = (1 - pnorm r B)⁻¹ := ENNReal.tsum_geometric _

theorem IsConvergent.inv {F : MvPowerSeries σ ℂ} (hF : IsConvergent F) :
    IsConvergent F⁻¹ := by
  classical
  by_cases hc : constantCoeff F = 0
  · rw [MvPowerSeries.inv_eq_zero.mpr hc]
    simpa using isConvergent_C (σ := σ) 0
  set c := constantCoeff F
  set B : MvPowerSeries σ ℂ := 1 - C c⁻¹ * F with hBdef
  have hB0 : constantCoeff B = 0 := by simp [B, c, hc]
  have hBF : 1 - B = C c⁻¹ * F := by simp [B]
  have hinv : F⁻¹ = C c⁻¹ * (1 - B)⁻¹ := by
    rw [MvPowerSeries.inv_eq_iff_mul_eq_one hc, mul_comm (C c⁻¹), mul_assoc, ← hBF,
      MvPowerSeries.inv_mul_cancel]
    simp [hB0]
  obtain ⟨r, hr, hBr⟩ := hF.mul (isConvergent_C c⁻¹) |>.neg |>.add (isConvergent_C 1)
  have hBr' : pnorm r B ≠ ⊤ := by
    convert hBr using 2
    simp [B, sub_eq_add_neg, add_comm, mul_comm]
  obtain ⟨t, ht0, -, ht⟩ := exists_pnorm_lt_of_coeff_eq_zero Finset.univ hBr'
    (fun d hd => by
      have : d = 0 := Finsupp.ext fun i => by simpa using hd i (Finset.mem_univ i)
      subst this
      simpa using hB0) (ε := 1) one_ne_zero
  set r' : σ → ℝ≥0 := fun i => if i ∈ Finset.univ then t * r i else r i
  have hr' : ∀ i, 0 < r' i := fun i => by simp [r', ht0, hr i]
  have hgeom : (1 - pnorm r' B)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt ht).ne'
  rw [hinv]
  exact (isConvergent_C c⁻¹).mul (.of_le hr' hgeom (pnorm_inv_one_sub_le hB0))

theorem isUnit_iff_constantCoeff_ne_zero {F : convergentSubalgebra σ} :
    IsUnit F ↔ constantCoeff (F : MvPowerSeries σ ℂ) ≠ 0 := by
  constructor
  · intro hF
    exact (hF.map ((constantCoeff (σ := σ) (R := ℂ)).comp
      (convergentSubalgebra σ).val.toRingHom)).ne_zero
  · intro h
    exact IsUnit.of_mul_eq_one (⟨(F : MvPowerSeries σ ℂ)⁻¹, F.2.inv⟩ : convergentSubalgebra σ)
      (Subtype.ext (MvPowerSeries.mul_inv_cancel _ h))

instance : IsLocalRing (convergentSubalgebra σ) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun F => ?_
  simp only [isUnit_iff_constantCoeff_ne_zero]
  by_cases h : constantCoeff (F : MvPowerSeries σ ℂ) = 0
  · right
    simp [h]
  · exact Or.inl h

theorem mem_maximalIdeal_iff {F : convergentSubalgebra σ} :
    F ∈ IsLocalRing.maximalIdeal (convergentSubalgebra σ) ↔
      constantCoeff (F : MvPowerSeries σ ℂ) = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff_ne_zero, not_not]

end Langlands.Analysis.ConvergentPowerSeries
