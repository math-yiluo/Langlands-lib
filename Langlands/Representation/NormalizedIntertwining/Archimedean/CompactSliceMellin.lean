import Langlands.Analysis.Meromorphic.CompactSliceSmoothness
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPolarAmplitudeMellin
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCotangentMellin
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Mellin numerators uniform on a compact set of right parameters -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Analysis (compactSlice compactSlice_apply continuousOn_compactSlice
  contDiffOn_top_compactSlice)
open Langlands.Archimedean.RealSwapLandingRankOne (cotan)
open Langlands.TruncatedMellin (denominator)

variable {W : Type*} [TopologicalSpace W] {k : Set W}

private theorem continuous_compactSlice {X : Type*} [TopologicalSpace X]
    {f : X × W → ℂ} (hf : Continuous f) : Continuous (compactSlice k f) :=
  continuousOn_univ.mp <| continuousOn_compactSlice (subset_univ k) hf.continuousOn

private theorem compactSlice_apply_of_continuous {X : Type*} [TopologicalSpace X]
    {f : X × W → ℂ} (hf : Continuous f) (x : X) (y : k) :
    compactSlice k f x y = f (x, y) :=
  compactSlice_apply (subset_univ k) hf.continuousOn (mem_univ x) y

private theorem compactSlice_integral_apply {X : Type*} [TopologicalSpace X]
    [CompactSpace k] [MeasurableSpace X] {μ : Measure X} {f : X × W → ℂ} (hf : Continuous f)
    (hi : Integrable (compactSlice k f) μ) (y : k) :
    (∫ x, compactSlice k f x ∂μ) y = ∫ x, f (x, y) ∂μ := by
  let e : C(k, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ y
  change e (∫ x, compactSlice k f x ∂μ) = _
  rw [← e.integral_comp_comm hi]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => compactSlice_apply_of_continuous hf x y))

namespace RealRankOneFourier

/-- The angle numerator with values in continuous functions on a compact
set of right parameters. -/
def compactSliceAngleNumerator (N : ℕ) (k : Set W) [CompactSpace k]
    (F : ℝ × W → ℂ) : ℂ → C(k, ℂ) :=
  angleNumerator N (compactSlice k F)

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- The Banach-valued real numerator is holomorphic on the continuation
half-plane and recovers every scalar root integral on the initial half-plane. -/
theorem compactSliceAngleNumerator_spec (N : ℕ) {t k : Set V} [CompactSpace k]
    (ht : IsOpen t) (hkt : k ⊆ t) {F : ℝ × V → ℂ} (hF : Continuous F)
    (hS : ContDiffOn ℝ ∞ F (univ ×ˢ t)) {u : Z → ℂ} (hu : Differentiable ℂ u)
    {G : Z → ℝ × V → ℂ} (hG : ∀ ν, 0 < (u ν).re → Continuous (G ν))
    (hAmp : ∀ ν, 0 < (u ν).re → ∀ y : k,
      HasCotangentAmplitude (fun x => G ν (x, y)) (fun θ => F (θ, y)) (u ν)) :
    DifferentiableOn ℂ (fun ν => compactSliceAngleNumerator N k F (u ν))
        {ν | -((N + 1 : ℕ) : ℝ) < (u ν).re} ∧
      ∀ ν, 0 < (u ν).re →
        Integrable (compactSlice k (G ν)) ∧
        ∀ y : k, compactSliceAngleNumerator N k F (u ν) y =
          denominator (N + 1) (u ν) • (∫ x, G ν (x, y)) := by
  have hB : ContDiff ℝ ∞ (compactSlice k F) :=
    contDiffOn_univ.mp (contDiffOn_top_compactSlice isOpen_univ ht hkt hS)
  have hBN : ContDiff ℝ (N + 1) (compactSlice k F) := hB.of_le (by simp)
  refine ⟨(differentiableOn_angleNumerator N hBN).comp hu.differentiableOn (fun _ h => h),
    fun ν hν => ?_⟩
  have h : HasCotangentAmplitude (compactSlice k (G ν)) (compactSlice k F) (u ν) := by
    intro θ hθ
    ext y
    rw [ContinuousMap.smul_apply, compactSlice_apply_of_continuous (hG ν hν),
      compactSlice_apply_of_continuous hF]
    exact hAmp ν hν y θ hθ
  have hi := h.integrable hB.continuous hν
  refine ⟨hi, fun y => ?_⟩
  rw [compactSliceAngleNumerator, h.numerator_eq_smul_integral N hBN hν, ContinuousMap.smul_apply,
    compactSlice_integral_apply (hG ν hν) hi y]

end RealRankOneFourier

namespace ComplexRankOne

/-- The polar numerator with values in continuous functions on a compact
set of right parameters. -/
def compactSlicePolarNumerator (N : ℕ) (k : Set W) [CompactSpace k]
    (F : (ℝ × ℝ) × W → ℂ) : ℂ → C(k, ℂ) :=
  polarAmplitudeNumerator N (compactSlice k F)

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- The Banach-valued complex numerator is holomorphic on the continuation
half-plane and recovers every scalar root integral on the initial half-plane. -/
theorem compactSlicePolarNumerator_spec (N : ℕ) {t k : Set V} [CompactSpace k]
    (ht : IsOpen t) (hkt : k ⊆ t) {F : (ℝ × ℝ) × V → ℂ} (hF : Continuous F)
    (hS : ContDiffOn ℝ ∞ F ((Ioo (-1 : ℝ) 1 ×ˢ univ) ×ˢ t))
    {u : Z → ℂ} (hu : Differentiable ℂ u)
    {G : Z → ℂ × V → ℂ} (hG : ∀ ν, 0 < (u ν).re → Continuous (G ν))
    (hAmp : ∀ ν, 0 < (u ν).re → ∀ y : k,
      HasPolarAmplitude (fun z => G ν (z, y)) (fun x => F (x, y)) (u ν)) :
    DifferentiableOn ℂ (fun ν => compactSlicePolarNumerator N k F (u ν))
        {ν | -((N + 1 : ℕ) : ℝ) < (2 * u ν).re} ∧
      ∀ ν, 0 < (u ν).re →
        Integrable (compactSlice k (G ν)) ∧
        ∀ y : k, compactSlicePolarNumerator N k F (u ν) y =
          denominator (N + 1) (2 * u ν) • (∫ z, G ν (z, y)) := by
  have hB : Continuous (compactSlice k F) := continuous_compactSlice hF
  have hBS : ContDiffOn ℝ ∞ (compactSlice k F) (Ioo (-1 : ℝ) 1 ×ˢ univ) :=
    contDiffOn_top_compactSlice (isOpen_Ioo.prod isOpen_univ) ht hkt hS
  refine ⟨(differentiableOn_polarAmplitudeNumerator N hB hBS).comp hu.differentiableOn (fun _ h => h),
    fun ν hν => ?_⟩
  have hc : Continuous (compactSlice k (G ν)) := continuous_compactSlice (hG ν hν)
  have h : HasPolarAmplitude (compactSlice k (G ν)) (compactSlice k F) (u ν) := by
    intro s hs θ hθ
    ext y
    rw [ContinuousMap.smul_apply, compactSlice_apply_of_continuous (hG ν hν),
      compactSlice_apply_of_continuous hF]
    exact hAmp ν hν y s hs θ hθ
  have hi := h.integrable hc hB hν
  refine ⟨hi, fun y => ?_⟩
  rw [compactSlicePolarNumerator, h.numerator_eq_smul_integral N hc hB hBS hν,
    ContinuousMap.smul_apply, compactSlice_integral_apply (hG ν hν) hi y]

end ComplexRankOne

end Langlands.NormalizedIntertwining.Archimedean
