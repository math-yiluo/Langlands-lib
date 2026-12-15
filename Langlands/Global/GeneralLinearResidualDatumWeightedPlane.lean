import Langlands.Global.GeneralLinearResidualDatumStripDecay

/-! # Integrability and Gram membership of weighted planes -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Set Submodule NumberField
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.Global.GeneralLinearResidual

namespace HeightIntervalChart
variable {r : ℕ} (D : HeightIntervalChart r)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

theorem continuous_planeParameter (x : D.Centre) : Continuous (D.planeParameter x) := by
  apply continuous_pi
  intro i
  unfold planeParameter intervalArray
  have hc := (intervalCentreEuclideanEquiv D.m D.d D.hm).symm.toContinuousLinearEquiv.continuous
  exact continuous_const.add (continuous_const.add ((Complex.continuous_ofReal.comp
    ((continuous_apply _).comp (continuous_subtype_val.comp hc))).mul continuous_const))

end HeightIntervalChart

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)
    {f : (Fin b → ℝ) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (i : Fin C.l) (D : HeightIntervalChart b) (hD : D.MatchesRanks d)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

/-- An interval coefficient with the original profile transforms reinserted. -/
def weightedPlaneKernel (f : (Fin b → ℝ) → ℂ) (x : D.Centre) (g : E → ℂ) (v : E) : ℂ :=
  C.laplaceWeight f i (D.planeParameter x v) * g v

include hf hs hD

theorem integrable_weightedPlaneKernel (x : D.Centre) {g : E → ℂ} (hm : AEStronglyMeasurable g volume)
    {B : ℝ} (hB : 0 ≤ B) (N : ℕ) (hg : ∀ v, ‖g v‖ ≤ B * (1 + ‖v‖) ^ N) :
    Integrable (C.weightedPlaneKernel i D f x g) := by
  rcases subsingleton_or_nontrivial (IntervalCentreEuclideanSpace D.m D.d) with h | h
  · exact Integrable.of_subsingleton
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let e := unitLineCoordinates u hu
  have hp : HasIntervalCentreStripGrowth hu 0 0 (fun w ζ => g (e (w, ζ.im))) :=
    ⟨B, N, hB, fun _ _ _ => hg _⟩
  obtain ⟨M, p, _, hd', hdec⟩ := C.stripDecay_laplaceWeight_mul hf hs i D hD x hu hp
  have hw := ((C.differentiable_laplaceWeight hf hs i).continuous.comp
    (D.continuous_planeParameter x)).aestronglyMeasurable (μ := volume)
  refine ((integrable_one_add_norm (μ := volume (α := E)) hd').const_mul M).mono' (hw.mul hm) ?_
  filter_upwards with y
  have hbound := hdec (e.symm y).1 ((0 : ℝ) + (e.symm y).2 * I) (by simp)
  simp only [D.lineParameter_eq_planeParameter x hu 0, zero_smul, add_zero, add_im, ofReal_im,
    mul_I_im, ofReal_re, zero_add, e, Prod.mk.eta, LinearEquiv.apply_symm_apply] at hbound
  exact hbound

theorem weightedPlane_zero_mem {A : Prop} (hA : D.k = 1 → A) (τ : Equiv.Perm (Fin b))
    {g : E → ℂ} (hm : AEStronglyMeasurable g volume) {B : ℝ} (hB : 0 ≤ B) (N : ℕ)
    (hg : ∀ v, ‖g v‖ ≤ B * (1 + ‖v‖) ^ N) :
    D.planeEntry 0 τ (C.weightedPlaneKernel i D f 0 g) ∈ intervalGramSpan b A :=
  D.planeEntry_zero_mem hA τ (C.integrable_weightedPlaneKernel hf hs i D hD 0 hm hB N hg)

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
