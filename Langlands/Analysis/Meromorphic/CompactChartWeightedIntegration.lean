import Langlands.Analysis.Meromorphic.CompactSliceSmoothness
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Integrals of smooth amplitudes over compact charts -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Analysis

variable {X W F : Type*} [MeasurableSpace X] {μ : Measure X}
  [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
  [TopologicalSpace.PseudoMetrizableSpace W]
  {k : Set W} [CompactSpace k]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F]

/-- Integrating pullbacks along a measurable chart against an integrable scalar
weight defines a bounded map on continuous amplitudes on the compact chart. -/
def compactChartWeightedIntegral (point : X → k) (hp : Measurable point)
    {weight : X → ℂ} (hw : Integrable weight μ) : C(k, F) →L[ℂ] F := by
  have hInt (f : C(k, F)) : Integrable (fun x => weight x • f (point x)) μ := by
    exact hw.smul_bdd ‖f‖ (f.continuous.comp_stronglyMeasurable hp.stronglyMeasurable).aestronglyMeasurable
      (ae_of_all _ fun x => f.norm_coe_le_norm (point x))
  let L : C(k, F) →ₗ[ℂ] F :=
    { toFun := fun f => ∫ x, weight x • f (point x) ∂μ
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, smul_add]
        exact integral_add (hInt f) (hInt g)
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_comm (weight _) c]
        exact integral_smul c (fun x => weight x • f (point x)) }
  refine L.mkContinuous (∫ x, ‖weight x‖ ∂μ) fun f => ?_
  calc
    ‖∫ x, weight x • f (point x) ∂μ‖ ≤ ∫ x, ‖weight x‖ * ‖f‖ ∂μ :=
      norm_integral_le_of_norm_le (hw.norm.mul_const ‖f‖)
        (ae_of_all _ fun x => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (point x)) (norm_nonneg _))
    _ = (∫ x, ‖weight x‖ ∂μ) * ‖f‖ := integral_mul_const _ _

@[simp]
theorem compactChartWeightedIntegral_apply (point : X → k) (hp : Measurable point)
    {weight : X → ℂ} (hw : Integrable weight μ) (f : C(k, F)) :
    compactChartWeightedIntegral point hp hw f = ∫ x, weight x • f (point x) ∂μ := rfl

variable {W₀ V : Type*} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [MeasurableSpace W₀] [BorelSpace W₀] [SecondCountableTopology W₀]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ F]

/-- For a fixed integrable weight and a measurable point map with compact range,
the integral preserves smooth dependence of the amplitude on real parameters. -/
theorem contDiffOn_integral_compactChart {s : Set V} {t k₀ : Set W₀} [CompactSpace k₀]
    (hs : IsOpen s) (ht : IsOpen t) (hk : k₀ ⊆ t)
    {f : V × W₀ → F} (hf : ContDiffOn ℝ ∞ f (s ×ˢ t))
    (point : X → k₀) (hp : Measurable point)
    {weight : X → ℂ} (hw : Integrable weight μ) :
    ContDiffOn ℝ ∞ (fun z => ∫ x, weight x • f (z, point x) ∂μ) s := by
  let L := compactChartWeightedIntegral (F := F) point hp hw
  have hL : ContDiff ℝ ∞ L := (L.restrictScalars ℝ).contDiff
  apply (hL.comp_contDiffOn (contDiffOn_top_compactSlice hs ht hk hf)).congr
  intro z hz
  change (∫ x, weight x • f (z, point x) ∂μ) = L (compactSlice k₀ f z)
  rw [show L (compactSlice k₀ f z) = ∫ x, weight x • compactSlice k₀ f z (point x) ∂μ from rfl]
  exact integral_congr_ae (ae_of_all _ fun x =>
    congrArg (weight x • ·) (compactSlice_apply hk hf.continuousOn hz (point x)).symm)

end Langlands.Analysis
