import Langlands.Global.GeneralLinearResidualDyadicMajorant
import Langlands.Global.GeneralLinearResidualDatumAdmissibleCentres
import Langlands.Global.GeneralLinearResidualIntervalCancellation

/-! # Imaginary gap coordinates for poles with a common first index -/
noncomputable section
open MeasureTheory Module
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart
variable {b : ℕ} (D : HeightIntervalChart b) (k : Fin D.k)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d
local notation "eD" => intervalCentreEuclideanEquiv D.m D.d D.hm
local notation "J" => {j : Fin D.k // j ≠ k}

theorem card_other : Fintype.card J = D.k - 1 := by
  rw [Fintype.card_subtype_compl (fun i => i = k)]
  simp

private def differences : E →ₗ[ℝ] (J → ℝ) where
  toFun v i := ((eD).symm v).val k - ((eD).symm v).val i
  map_add' v w := by ext i; simp; ring
  map_smul' t v := by ext i; simp [mul_sub]

private theorem differences_injective : Function.Injective (D.differences k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  let w := (eD).symm v
  have hw (i : Fin D.k) : w.val i = w.val k := by
    by_cases hi : i = k
    · rw [hi]
    exact (sub_eq_zero.mp (congrFun hv ⟨i,hi⟩)).symm
  have he := w.property
  rw [LinearMap.mem_ker, intervalCentreForm_apply] at he
  simp only [hw, ← Finset.sum_mul] at he
  have hz := (mul_eq_zero.mp he).resolve_left D.centreWeight_pos.ne'
  apply (eD).symm.injective
  rw [map_zero]
  exact Subtype.ext (funext fun i => (hw i).trans hz)

/-- Coordinates given by the differences from a fixed centre. -/
def relativeCoordinates : E ≃L[ℝ] (J → ℝ) :=
  (LinearEquiv.ofInjectiveOfFinrankEq (D.differences k) (D.differences_injective k)
    (by rw [D.finrank_plane, finrank_pi, D.card_other])).toContinuousLinearEquiv

theorem relativeCoordinates_apply (v : E) (j : J) :
    D.relativeCoordinates k v j = ((eD).symm v).val k - ((eD).symm v).val j := rfl

theorem relativeCoordinates_bound (v : E) (j : J) :
    1 + |D.relativeCoordinates k v j| ≤ 2 * (1 + ‖v‖) := by
  have h (i : Fin D.k) : ‖((eD).symm v).val i‖ ≤ ‖v‖ := by
    have hv := PiLp.norm_apply_le (eD ((eD).symm v)).val ⟨i, ⟨0, D.hm i⟩⟩
    change ‖((eD).symm v).val i‖ ≤ ‖eD ((eD).symm v)‖ at hv
    rwa [LinearEquiv.apply_symm_apply] at hv
  rw [D.relativeCoordinates_apply, ← Real.norm_eq_abs]
  linarith [norm_sub_le (((eD).symm v).val k) (((eD).symm v).val j), h k, h j]

/-- Dyadic kernel in all relative imaginary coordinates. -/
def relativeMajorant (n : ℕ) (v : E) : ℝ := ∏ i, dyadicMajorant n (D.relativeCoordinates k v i)

theorem relativeMajorant_nonneg (n : ℕ) (v : E) : 0 ≤ D.relativeMajorant k n v :=
  Finset.prod_nonneg fun _ _ => dyadicMajorant.nonneg _ _

theorem relativeMajorant_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n →
    Integrable (D.relativeMajorant k n) ∧
    (∫ v, D.relativeMajorant k n v) ≤ B * (n : ℝ) ^ (D.k - 1) := by
  unfold relativeMajorant
  simpa only [D.card_other] using dyadicMajorant.product_bound (D.relativeCoordinates k)

theorem relativeMajorant_poles (n : ℕ) (v : E) (z : Fin D.k → ℂ)
    (hz : ∀ i, (z i).im = ((eD).symm v).val i) (I : Finset (Fin D.k × Fin D.k))
    (hI : ∀ p ∈ I, 1 + ((2 : ℝ) ^ n)⁻¹ ≤ (z p.1).re - (z p.2).re)
    (hfar : ∀ p ∈ I, p.1 ≠ k → 2 ≤ (z p.1).re - (z p.2).re) :
    ‖coordinateDifferenceProduct I 1 z‖⁻¹ ≤ D.relativeMajorant k n v *
      (2 * (1 + ‖v‖)) ^ (2 * (D.k - 1)) := by
  let d := fun p : Fin D.k × Fin D.k => ‖z p.1 - z p.2 - 1‖⁻¹
  let S := I.filter fun p => p.1 = k
  let T := I.filter fun p => ¬p.1 = k
  have ht : (∏ p ∈ T, d p) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ => by unfold d; positivity) fun p hp => ?_
    obtain ⟨hi, hn⟩ := Finset.mem_filter.mp hp
    apply inv_le_one_of_one_le₀
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re, Complex.sub_re, Complex.one_re]
    linarith [hfar p hi hn]
  have he (p : ↥S) : p.val.2 ≠ k := by
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp p.property
    have h := hI p.val hi
    intro ho
    rw [he, ho, sub_self] at h
    exact (not_lt_of_ge h) (by positivity)
  let e : ↥S → J := fun p => ⟨p.val.2, he p⟩
  have hinj : Function.Injective e := by
    intro p q heq
    exact Subtype.ext (Prod.ext (((Finset.mem_filter.mp p.property).2).trans
      (Finset.mem_filter.mp q.property).2.symm) (congrArg Subtype.val heq))
  let c := (2 * (1 + ‖v‖)) ^ 2
  let g := fun j : J => dyadicMajorant n (D.relativeCoordinates k v j) * c
  have hg (j : J) : dyadicMajorant n (D.relativeCoordinates k v j) *
      (1 + |D.relativeCoordinates k v j|) ^ 2 ≤ g j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (D.relativeCoordinates_bound k v j) 2)
      (dyadicMajorant.nonneg _ _)
  unfold coordinateDifferenceProduct
  rw [Complex.norm_prod, ← Finset.prod_inv_distrib, ← Finset.prod_filter_mul_prod_filter_not I (fun p => p.1 = k)]
  change (∏ p ∈ S, d p) * (∏ p ∈ T, d p) ≤ _
  refine (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => by unfold d; positivity) ht).trans ?_
  have hprod : (∏ j, g j) = D.relativeMajorant k n v * (2 * (1 + ‖v‖)) ^ (2 * (D.k - 1)) := by
    unfold g c relativeMajorant
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, D.card_other, pow_mul]
  rw [← hprod, ← Finset.prod_attach S d]
  refine Finset.prod_le_prod_of_injOn₀ e hinj.injOn (Finset.subset_univ _) ?_
    (fun _ _ => by unfold d; positivity) (fun j _ _ => (dyadicMajorant.base n _).trans (hg j))
  intro p _
  obtain ⟨hi, hk⟩ := Finset.mem_filter.mp p.property
  let w := z p.val.1 - z p.val.2 - 1
  have hr : ((2 : ℝ) ^ n)⁻¹ ≤ ‖w‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    unfold w
    rw [Complex.sub_re, Complex.sub_re, Complex.one_re]
    linarith [hI _ hi]
  have him : |D.relativeCoordinates k v (e p)| ≤ ‖w‖ := by
    have hw : D.relativeCoordinates k v (e p) = w.im := by
      rw [D.relativeCoordinates_apply]
      unfold w
      rw [Complex.sub_im, Complex.sub_im, Complex.one_im, sub_zero, hz, hz, hk]
    rw [hw]
    exact Complex.abs_im_le_norm _
  apply le_trans _ (hg (e p))
  apply (inv_le_iff_one_le_mul₀ ((by positivity : 0 < ((2 : ℝ) ^ n)⁻¹).trans_le hr)).mpr
  exact dyadicMajorant.pole hr him

end Langlands.Global.GeneralLinearResidual.HeightIntervalChart
