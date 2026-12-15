import Langlands.Global.GeneralLinearResidualIntervalWeylShift

/-! # Euclidean planes in the interval Gram expansion -/
noncomputable section
open Complex Filter Langlands.Analysis MeasureTheory Set Submodule
open scoped ComplexConjugate NNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart

variable {r : ℕ} (C : HeightIntervalChart r)
local notation "Y" => (Fin r → ℝ)
local notation "W" => Equiv.Perm (Fin r)
local notation "E" => IntervalCentreEuclideanSpace C.m C.d
local notation "eC" => intervalCentreEuclideanEquiv C.m C.d C.hm

/-- Block parameters on the plane of real centre `x`, with Euclidean imaginary coordinates. -/
def planeParameter (x : C.Centre) (v : E) (j : Fin r) : ℂ :=
  intervalArray (C.m (C.slots j).1) ((x.val (C.slots j).1 : ℂ) +
    ((eC).symm v).val (C.slots j).1 * I) (C.slots j).2

/-- Weyl integral with respect to Euclidean volume on the imaginary centre space. -/
def planeEntry (x : C.Centre) (τ : W) (K : E → ℂ) (y z : Y) : ℂ :=
  conj (∫ v, K v * weylHeightTest τ y z (C.planeParameter x v))

theorem lineParameter_eq_planeParameter (x : C.Centre) {u : E} (hu : ‖u‖ = 1)
    (a : ℝ) (v : E) :
    C.lineParameter x u ((unitLineCoordinates u hu).symm v).1
      (a + ((unitLineCoordinates u hu).symm v).2 * I) =
    C.planeParameter (x + a • (eC).symm u) v := by
  obtain ⟨⟨w,s⟩, rfl⟩ := (unitLineCoordinates u hu).surjective v
  funext j
  rw [LinearEquiv.symm_apply_apply, unitLineCoordinates_apply]
  simp only [lineParameter, planeParameter, intervalArray, intervalCentreLine, map_add, map_smul,
    Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ofReal_add, ofReal_mul]
  ring

theorem wallEntry_eq_planeEntry (x : C.Centre) {u : E} (hu : ‖u‖ = 1)
    (τ : W) (F : (ℝ ∙ u)ᗮ → ℂ → ℂ) (a : ℝ) :
    C.wallEntry x hu τ F a = C.planeEntry (x + a • (eC).symm u) τ
      (intervalCentreWallIntegrand hu F a) := by
  funext y z
  simp only [wallEntry, planeEntry, C.lineParameter_eq_planeParameter x hu a]

theorem planeParameter_zero (v : E) : C.planeParameter 0 v = C.parameter ((eC).symm v) := by
  funext i
  apply Complex.ext <;> simp [planeParameter, intervalArray, parameter]

/-- The same positive Haar factor works for all real parts, kernels and Weyl tests. -/
theorem exists_planeEntry_scale : ∃ c : ℝ≥0, 0 < c ∧ ∀ (x : C.Centre) (τ : W) (K : E → ℂ),
    (Integrable K → Integrable (K ∘ eC) Measure.addHaar) ∧
    C.planeEntry x τ K = (c : ℂ) • (fun y z => conj (∫ v, K ((eC) v) *
      weylHeightTest τ y z (C.planeParameter x ((eC) v)) ∂Measure.addHaar)) := by
  let e := (eC).symm.toContinuousLinearEquiv
  let m := e.toHomeomorph.toMeasurableEquiv
  let μ := Measure.map e volume
  have : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  obtain ⟨c, hc, hμ⟩ : ∃ c : ℝ≥0, 0 < c ∧ μ = c • Measure.addHaar :=
    ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
      Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨c, hc, fun x τ K => ⟨?_, ?_⟩⟩
  · intro hK
    have hi : Integrable (K ∘ m.symm) μ := by
      apply (integrable_map_equiv m _).mpr
      simpa [Function.comp_def] using hK
    rw [hμ] at hi
    have hi' := hi.smul_measure_nnreal (c := c⁻¹)
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hi'
    exact hi'
  · funext y z
    let f (v : E) := K v * weylHeightTest τ y z (C.planeParameter x v)
    have h : (∫ v, f v) = c • ∫ v, f (m.symm v) ∂Measure.addHaar := by
      calc
        _ = ∫ v, f (m.symm v) ∂μ := by
          change _ = ∫ v, f (m.symm v) ∂Measure.map m volume
          rw [integral_map_equiv]
          simp
        _ = _ := by rw [hμ, integral_smul_nnreal_measure]
    change conj (∫ v, f v) = (c : ℂ) * conj (∫ v, f (m.symm v) ∂Measure.addHaar)
    rw [h, NNReal.smul_def, Complex.real_smul, map_mul, Complex.conj_ofReal]

theorem planeEntry_zero_mem {A : Prop} (hA : C.k = 1 → A) (τ : W) {K : E → ℂ}
    (hK : Integrable K) : C.planeEntry 0 τ K ∈ intervalGramSpan r A := by
  obtain ⟨c, _, h⟩ := C.exists_planeEntry_scale
  obtain ⟨hi, he⟩ := h 0 τ K
  simp only [C.planeParameter_zero, LinearEquiv.symm_apply_apply] at he
  rw [he]
  exact Submodule.smul_mem _ _ (intervalGramSpan_of_weylIntegral C hA τ (hi hK))

/-- Move an integral in centre coordinates to the Euclidean contour. -/
theorem exists_centreEntry_scale : ∃ c : ℝ≥0, 0 < c ∧ ∀ (x : C.Centre) (τ : W) (K : C.Centre → ℂ),
    (Integrable K Measure.addHaar → Integrable (K ∘ (eC).symm)) ∧
    (fun y z => conj (∫ v, K v * weylHeightTest τ y z (C.planeParameter x ((eC) v))
      ∂Measure.addHaar)) = (c : ℂ) • C.planeEntry x τ (K ∘ (eC).symm) := by
  obtain ⟨c, hc, h⟩ := C.exists_planeEntry_scale
  refine ⟨c⁻¹, inv_pos.mpr hc, fun x τ K => ⟨?_, ?_⟩⟩
  · intro hK
    let e := (eC).symm.toContinuousLinearEquiv
    let μ := Measure.map e volume
    have : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
    obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, μ = s • Measure.addHaar :=
      ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
    apply (integrable_map_equiv e.toHomeomorph.toMeasurableEquiv K).mp
    change Integrable K μ
    rw [hs]
    exact hK.smul_measure_nnreal
  · rw [(h x τ _).2, smul_smul, ← Complex.ofReal_mul, ← NNReal.coe_mul, inv_mul_cancel₀ hc.ne']
    simp [Function.comp_apply]

end Langlands.Global.GeneralLinearResidual.HeightIntervalChart
