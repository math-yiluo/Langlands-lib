import Langlands.Analysis.OrthogonalHyperplaneGraphMeasure
import Langlands.Global.GeneralLinearResidualSingletonBallShift

/-!
# Euclidean residue measure at a singleton crossing

For two intervals of equal block rank the centre difference has a normal
with coordinates `1 / m t` and `-1 / m h` on the two intervals. Projection
along the slicing line converts the reciprocal slope in the line residue
to the reciprocal length of this normal on the crossing hyperplane.
-/

noncomputable section

open Langlands.Analysis MeasureTheory Metric Set Submodule
open scoped RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {k : ℕ} {m d : Fin k → ℕ}

private def differenceNormalCoordinates (m : Fin k → ℕ) (t h : Fin k) : Fin k → ℝ :=
  Pi.single t (m t : ℝ)⁻¹ - Pi.single h (m h : ℝ)⁻¹

private theorem sum_mul_differenceNormalCoordinates
    (hm : ∀ i, 0 < m i) (t h : Fin k) (a : Fin k → ℝ) :
    (∑ i, (m i : ℝ) * differenceNormalCoordinates m t h i * a i) = a t - a h := by
  have ht : (m t : ℝ) ≠ 0 := by exact_mod_cast (hm t).ne'
  have hh : (m h : ℝ) ≠ 0 := by exact_mod_cast (hm h).ne'
  simp [differenceNormalCoordinates, Pi.single_apply, mul_sub, sub_mul, mul_ite, ite_mul,
    Finset.sum_sub_distrib, ht, hh]

/-- In the Euclidean metric on the expanded block parameters, the normal
of the centre difference has nonzero coordinates only at the two intervals.
Their equal ranks make the normal satisfy the central equation. -/
def intervalCentreDifferenceNormal (hm : ∀ i, 0 < m i) {t h : Fin k} (hd : d t = d h) :
    IntervalCentreEuclideanSpace m d :=
  intervalCentreEuclideanEquiv m d hm ⟨differenceNormalCoordinates m t h, by
    change intervalCentreForm m d (differenceNormalCoordinates m t h) = 0
    simp only [intervalCentreForm_apply, Nat.cast_mul]
    simp_rw [mul_right_comm _ (d _ : ℝ), sum_mul_differenceNormalCoordinates hm]
    rw [hd, sub_self]⟩

theorem inner_intervalCentreDifferenceNormal (hm : ∀ i, 0 < m i) {t h : Fin k}
    (hd : d t = d h) (w : IntervalCentreEuclideanSpace m d) :
    ⟪intervalCentreDifferenceNormal hm hd, w⟫ = intervalCentreDifference hm t h w := by
  obtain ⟨z, rfl⟩ := (intervalCentreEuclideanEquiv m d hm).surjective w
  rw [intervalCentreDifference_apply, LinearEquiv.symm_apply_apply]
  change ⟪intervalCentreExpand m d _, intervalCentreExpand m d z⟫ = _
  rw [PiLp.inner_apply, Fintype.sum_sigma]
  simp only [intervalCentreExpand_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sum_mul_differenceNormalCoordinates hm t h z.val]
  apply Finset.sum_congr rfl
  intro i _
  change (m i : ℝ) * (z.val i * differenceNormalCoordinates m t h i) =
    (m i : ℝ) * differenceNormalCoordinates m t h i * z.val i
  ring

theorem norm_sq_intervalCentreDifferenceNormal (hm : ∀ i, 0 < m i) {t h : Fin k}
    (hth : t ≠ h) (hd : d t = d h) :
    ‖intervalCentreDifferenceNormal hm hd‖ ^ 2 = (m t : ℝ)⁻¹ + (m h : ℝ)⁻¹ := by
  rw [← real_inner_self_eq_norm_sq, inner_intervalCentreDifferenceNormal,
    intervalCentreDifference_apply]
  simp [intervalCentreDifferenceNormal, differenceNormalCoordinates,
    hth, hth.symm, sub_neg_eq_add]

/-- The unit normal pointing in the direction of increasing centre difference. -/
def intervalCentreDifferenceUnitNormal (hm : ∀ i, 0 < m i) {t h : Fin k} (hd : d t = d h) :
    IntervalCentreEuclideanSpace m d :=
  ‖intervalCentreDifferenceNormal hm hd‖⁻¹ • intervalCentreDifferenceNormal hm hd

private theorem norm_intervalCentreDifferenceNormal_pos (hm : ∀ i, 0 < m i) {t h : Fin k}
    (hth : t ≠ h) (hd : d t = d h) :
    0 < ‖intervalCentreDifferenceNormal hm hd‖ := by
  have ht : 0 < (m t : ℝ) := by exact_mod_cast hm t
  have hh : 0 < (m h : ℝ) := by exact_mod_cast hm h
  by_contra! h
  have hz := le_antisymm h (norm_nonneg (intervalCentreDifferenceNormal hm hd))
  have hs := norm_sq_intervalCentreDifferenceNormal hm hth hd
  rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  linarith [inv_pos.mpr ht, inv_pos.mpr hh]

theorem inv_norm_intervalCentreDifferenceNormal (hm : ∀ i, 0 < m i) {t h : Fin k}
    (hth : t ≠ h) (hd : d t = d h) :
    ‖intervalCentreDifferenceNormal hm hd‖⁻¹ =
      √((m t : ℝ) * (m h : ℝ) / ((m t : ℝ) + (m h : ℝ))) := by
  have ht : 0 < (m t : ℝ) := by exact_mod_cast hm t
  have hh : 0 < (m h : ℝ) := by exact_mod_cast hm h
  apply (sq_eq_sq₀ (inv_nonneg.mpr (norm_nonneg _)) (Real.sqrt_nonneg _)).mp
  rw [inv_pow, norm_sq_intervalCentreDifferenceNormal hm hth hd,
    Real.sq_sqrt (div_nonneg (mul_nonneg ht.le hh.le) (add_nonneg ht.le hh.le))]
  field_simp [ht.ne', hh.ne', (add_pos ht hh).ne']
  exact add_comm _ _

theorem norm_intervalCentreDifferenceUnitNormal (hm : ∀ i, 0 < m i) {t h : Fin k}
    (hth : t ≠ h) (hd : d t = d h) :
    ‖intervalCentreDifferenceUnitNormal hm hd‖ = 1 := by
  have hn := norm_intervalCentreDifferenceNormal_pos hm hth hd
  rw [intervalCentreDifferenceUnitNormal, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

theorem inner_intervalCentreDifferenceUnitNormal (hm : ∀ i, 0 < m i) {t h : Fin k}
    (hd : d t = d h) (w : IntervalCentreEuclideanSpace m d) :
    ⟪intervalCentreDifferenceUnitNormal hm hd, w⟫ =
      ‖intervalCentreDifferenceNormal hm hd‖⁻¹ * intervalCentreDifference hm t h w := by
  calc
    _ = ‖intervalCentreDifferenceNormal hm hd‖⁻¹ * ⟪intervalCentreDifferenceNormal hm hd, w⟫ :=
      real_inner_smul_left (intervalCentreDifferenceNormal hm hd) w _
    _ = _ := by rw [inner_intervalCentreDifferenceNormal]

private theorem intervalCentreDifferenceUnitNormal_slope_pos (hm : ∀ i, 0 < m i) {t h : Fin k}
    (hth : t ≠ h) (hd : d t = d h) {u : IntervalCentreEuclideanSpace m d}
    (hc : 0 < intervalCentreDifference hm t h u) :
    0 < ⟪intervalCentreDifferenceUnitNormal hm hd, u⟫ := by
  rw [inner_intervalCentreDifferenceUnitNormal]
  exact mul_pos (inv_pos.mpr (norm_intervalCentreDifferenceNormal_pos hm hth hd)) hc

/-- Projection along the slicing direction onto the imaginary crossing plane. -/
def singletonCrossingProjection (hm : ∀ i, 0 < m i) {t h : Fin k}
    (hth : t ≠ h) (hd : d t = d h) {u : IntervalCentreEuclideanSpace m d}
    (hc : 0 < intervalCentreDifference hm t h u) :
    IntervalCentreEuclideanSpace m d →L[ℝ] (ℝ ∙ intervalCentreDifferenceUnitNormal hm hd)ᗮ :=
  orthogonalProjectionAlong _ u (intervalCentreDifferenceUnitNormal_slope_pos hm hth hd hc).ne'

theorem coe_singletonCrossingProjection (hm : ∀ i, 0 < m i) {t h : Fin k}
    (hth : t ≠ h) (hd : d t = d h) {u : IntervalCentreEuclideanSpace m d}
    (hc : 0 < intervalCentreDifference hm t h u) (w : IntervalCentreEuclideanSpace m d) :
    (singletonCrossingProjection hm hth hd hc w : IntervalCentreEuclideanSpace m d) =
      w - (intervalCentreDifference hm t h w / intervalCentreDifference hm t h u) • u := by
  simp only [singletonCrossingProjection, coe_orthogonalProjectionAlong,
    inner_intervalCentreDifferenceUnitNormal]
  rw [mul_div_mul_left _ _ (inv_ne_zero (norm_intervalCentreDifferenceNormal_pos hm hth hd).ne')]

/-- The reciprocal slope in the line residue is the Euclidean Jacobian of
the graph times the reciprocal norm of the centre-difference normal. -/
theorem measurePreserving_singletonCrossingProjection (hm : ∀ i, 0 < m i) {t h : Fin k}
    (hth : t ≠ h) (hd : d t = d h) {u : IntervalCentreEuclideanSpace m d}
    (hu : ‖u‖ = 1) (hc : 0 < intervalCentreDifference hm t h u) :
    MeasurePreserving (fun w : (ℝ ∙ u)ᗮ => singletonCrossingProjection hm hth hd hc w)
      (ENNReal.ofReal ((intervalCentreDifference hm t h u)⁻¹) • volume)
      (ENNReal.ofReal (‖intervalCentreDifferenceNormal hm hd‖⁻¹) • volume) := by
  have hv := norm_intervalCentreDifferenceUnitNormal hm hth hd
  have hδ := intervalCentreDifferenceUnitNormal_slope_pos hm hth hd hc
  have hN := norm_intervalCentreDifferenceNormal_pos hm hth hd
  have hscaled := (measurePreserving_orthogonalProjectionAlong hv hu hδ).smul_measure
    (ENNReal.ofReal (‖intervalCentreDifferenceNormal hm hd‖⁻¹))
  have hfactor : ‖intervalCentreDifferenceNormal hm hd‖⁻¹ *
      ⟪intervalCentreDifferenceUnitNormal hm hd, u⟫⁻¹ =
      (intervalCentreDifference hm t h u)⁻¹ := by
    rw [inner_intervalCentreDifferenceUnitNormal]
    field_simp [hN.ne', hc.ne']
  rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hN.le), hfactor] at hscaled
  exact hscaled

theorem coe_singletonCrossingProjection_eq_pole (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    {t h : Fin k} (hth : t ≠ h) (hd : d t = d h) {u : IntervalCentreEuclideanSpace m d}
    (hc : 0 < intervalCentreDifference hm t h u) (w : IntervalCentreEuclideanSpace m d) :
    (singletonCrossingProjection hm hth hd hc w : IntervalCentreEuclideanSpace m d) =
      w + (singletonLinePole hm x t (intervalCentreDifference hm t h u) h w).im • u := by
  rw [coe_singletonCrossingProjection, singletonLinePole_im, neg_div, neg_smul, sub_eq_add_neg]

/-- The strict height cutoff for a line residue is the open ball cutoff
on the imaginary crossing plane. -/
theorem singletonCrossingProjection_mem_ball_iff (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    {t h : Fin k} (hth : t ≠ h) (hd : d t = d h) {u : IntervalCentreEuclideanSpace m d}
    (hu : ‖u‖ = 1) (hc : 0 < intervalCentreDifference hm t h u)
    (w : (ℝ ∙ u)ᗮ) {R : ℝ} (hR : 0 < R) :
    let s := (singletonLinePole hm x t (intervalCentreDifference hm t h u) h w).im
    let H := √(R ^ 2 - ‖w‖ ^ 2)
    singletonCrossingProjection hm hth hd hc w ∈ ball 0 R ↔ w ∈ closedBall 0 R ∧ -H < s ∧ s < H := by
  dsimp only
  let s := (singletonLinePole hm x t (intervalCentreDifference hm t h u) h w).im
  have hw₀ : ⟪u, (w : IntervalCentreEuclideanSpace m d)⟫ = 0 :=
    mem_orthogonal_singleton_iff_inner_right.mp w.property
  have ho : ⟪(w : IntervalCentreEuclideanSpace m d), s • u⟫ = 0 := by
    calc
      _ = s * ⟪u, (w : IntervalCentreEuclideanSpace m d)⟫ :=
        (real_inner_smul_right (w : IntervalCentreEuclideanSpace m d) u s).trans
          (congrArg (s * ·) (real_inner_comm u (w : IntervalCentreEuclideanSpace m d)))
      _ = 0 := by rw [hw₀, mul_zero]
  have hsq : ‖singletonCrossingProjection hm hth hd hc w‖ ^ 2 = ‖w‖ ^ 2 + s ^ 2 := by
    rw [← Submodule.norm_coe, coe_singletonCrossingProjection_eq_pole hm x]
    change ‖(w : IntervalCentreEuclideanSpace m d) + s • u‖ ^ 2 = _
    simpa only [← pow_two, Submodule.norm_coe, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
      using norm_add_sq_eq_norm_sq_add_norm_sq_real ho
  have hnorm : ‖singletonCrossingProjection hm hth hd hc w‖ < R ↔ ‖w‖ ^ 2 + s ^ 2 < R ^ 2 := by
    calc
      _ ↔ ‖singletonCrossingProjection hm hth hd hc w‖ ^ 2 < R ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) hR.le).symm
      _ ↔ _ := by rw [hsq]
  rw [mem_ball, dist_zero_right, mem_closedBall, dist_zero_right]
  refine hnorm.trans ?_
  change _ ↔ ‖w‖ ≤ R ∧ -√(R ^ 2 - ‖w‖ ^ 2) < s ∧ s < √(R ^ 2 - ‖w‖ ^ 2)
  have hrad (hw : ‖w‖ ≤ R) : 0 ≤ R ^ 2 - ‖w‖ ^ 2 :=
    sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg w) hR.le).mpr hw)
  constructor
  · intro h
    have hw : ‖w‖ ≤ R := (sq_le_sq₀ (norm_nonneg w) hR.le).mp (by linarith [sq_nonneg s])
    refine ⟨hw, abs_lt_of_sq_lt_sq' ?_ (Real.sqrt_nonneg _)⟩
    rw [Real.sq_sqrt (hrad hw)]
    linarith
  · rintro ⟨hw, hlo, hhi⟩
    have h := sq_lt_sq' hlo hhi
    rw [Real.sq_sqrt (hrad hw)] at h
    linarith

/-- Move the reciprocal slope out of a residue integral and integrate
over the open ball in the imaginary crossing plane. -/
theorem setIntegral_singletonCrossingProjection (hm : ∀ i, 0 < m i) {t h : Fin k}
    (hth : t ≠ h) (hd : d t = d h) {u : IntervalCentreEuclideanSpace m d}
    (hu : ‖u‖ = 1) (hc : 0 < intervalCentreDifference hm t h u) (R : ℝ)
    {g : (ℝ ∙ intervalCentreDifferenceUnitNormal hm hd)ᗮ → ℂ} (hg : StronglyMeasurable g) :
    let P := fun w : (ℝ ∙ u)ᗮ => singletonCrossingProjection hm hth hd hc w
    (intervalCentreDifference hm t h u)⁻¹ • (∫ w in P ⁻¹' ball 0 R, g (P w)) =
      ‖intervalCentreDifferenceNormal hm hd‖⁻¹ • (∫ y in ball 0 R, g y) := by
  let P := fun w : (ℝ ∙ u)ᗮ => singletonCrossingProjection hm hth hd hc w
  let A := ENNReal.ofReal ((intervalCentreDifference hm t h u)⁻¹)
  let B := ENNReal.ofReal (‖intervalCentreDifferenceNormal hm hd‖⁻¹)
  have hP := (measurePreserving_singletonCrossingProjection hm hth hd hu hc).restrict_preimage
    (s := ball 0 R) isOpen_ball.measurableSet
  have he : (∫ w, g (P w) ∂(A • volume).restrict (P ⁻¹' ball 0 R)) =
      ∫ y, g y ∂(B • volume).restrict (ball 0 R) := by
    rw [← hP.map_eq, integral_map_of_stronglyMeasurable hP.measurable hg]
  simpa only [A, B, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg _))] using he

end Langlands.Global.GeneralLinearResidual
