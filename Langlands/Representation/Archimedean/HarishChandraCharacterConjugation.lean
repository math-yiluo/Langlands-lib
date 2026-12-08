import Langlands.Analysis.OperatorTraceProof
import Langlands.Representation.Archimedean.HarishChandraTemperedCharacterDensity
import Mathlib.MeasureTheory.Group.ModularCharacter

/-! # Conjugation of the integrated action and its trace -/

noncomputable section

open Function MeasureTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped ContDiff Manifold NNReal

set_option autoImplicit false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

@[simp]
theorem conjugateManifoldTest_apply (a : G) (f : ManifoldTestFunction I G) (x : G) :
    (conjugateManifoldTest I a f : G → ℂ) x = (f : G → ℂ) (a * x * a⁻¹) := rfl

/-- Pullback of manifold tests by conjugation as a complex-linear map. -/
def conjugateManifoldTestLinear (a : G) : ManifoldTestFunction I G →ₗ[ℂ] ManifoldTestFunction I G where
  toFun := conjugateManifoldTest I a
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ => rfl)

omit [ChartedSpace H G] [LieGroup I ∞ G] in
/-- The Haar pushforward by `x ↦ a⁻¹ * x * a` has the same factor as right
translation by `a`. -/
theorem map_inv_conjugation_eq_modularCharacter_smul [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.InnerRegular] (a : G) :
    Measure.map (fun x : G => a⁻¹ * x * a) μ = Measure.modularCharacterFun a • μ := by
  change Measure.map ((· * a) ∘ (a⁻¹ * ·)) μ = _
  rw [← Measure.map_map (measurable_mul_const a) (measurable_const_mul a⁻¹),
    map_mul_left_eq_self, Measure.map_right_mul_eq_modularCharacterFun_smul]

namespace IrreducibleUnitaryHilbertRepresentation

variable [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  (π : IrreducibleUnitaryHilbertRepresentation G K) (μ : Measure G) [μ.IsHaarMeasure]

/-- The integrated action on the conjugated test is operator conjugation
multiplied by the Haar pushforward factor. -/
theorem integratedAction_conjugate (a : G) (f : ManifoldTestFunction I G)
    (c : ℝ≥0) (hμ : Measure.map (fun x : G => a⁻¹ * x * a) μ = c • μ) :
    π.integratedAction I μ (conjugateManifoldTest I a⁻¹ f) =
      ((c : ℝ) : ℂ) • ((π.action a).comp (π.integratedAction I μ f)).comp (π.action a⁻¹) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let B := (Homeomorph.mulLeft a⁻¹).trans (Homeomorph.mulRight a)
  have hB (x : G) : B x = a⁻¹ * x * a := rfl
  ext v
  let F (x : G) := (f : G → ℂ) x • π.action x (π.action a⁻¹ v)
  have hv : Continuous (fun x : G => π.action x (π.action a⁻¹ v)) :=
    π.continuous_action.comp (continuous_id.prodMk continuous_const)
  have hF : Integrable F μ :=
    (f.contMDiff.continuous.smul hv).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
  simp only [smul_apply, ContinuousLinearMap.comp_apply, integratedAction_apply,
    conjugateManifoldTest_apply, inv_inv]
  calc
    (∫ x, (f : G → ℂ) (a⁻¹ * x * a) • π.action x v ∂μ) =
        ∫ x, π.action a (F (B x)) ∂μ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      have h : a * (B x) * a⁻¹ = x := by rw [hB]; group
      have hπ : π.action a (π.action (B x) (π.action a⁻¹ v)) = π.action x v := by
        simpa only [map_mul, mul_apply_eq_comp] using congrArg (fun y => π.action y v) h
      change (f : G → ℂ) (B x) • π.action x v = π.action a (F (B x))
      simp only [F, map_smul, hπ]
    _ = ∫ x, π.action a (F x) ∂(Measure.map B μ) :=
      (B.measurableEmbedding.integral_map (fun x => π.action a (F x))).symm
    _ = (c : ℝ) • ∫ x, π.action a (F x) ∂μ := by
      rw [show Measure.map B μ = c • μ from hμ, integral_smul_nnreal_measure, NNReal.smul_def]
    _ = _ := by
      rw [(π.action a).integral_comp_comm hF, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl

/-- The trace of the conjugate test transforms by the Haar pushforward factor. -/
theorem operatorTrace_integratedAction_conjugate (a : G) (f : ManifoldTestFunction I G)
    (c : ℝ≥0) (hμ : Measure.map (fun x : G => a⁻¹ * x * a) μ = c • μ)
    (hTrace : IsTraceClass (π.integratedAction I μ f)) :
    operatorTrace (π.integratedAction I μ (conjugateManifoldTest I a⁻¹ f)) =
      ((c : ℝ) : ℂ) * operatorTrace (π.integratedAction I μ f) := by
  let A := π.integratedAction I μ f
  have h := operatorTraceCyclicity π.Space π.Space A (π.action a) (π.action a⁻¹) hTrace
  have hInv : (π.action a⁻¹).comp (π.action a) = ContinuousLinearMap.id ℂ π.Space := by
    change π.action a⁻¹ * π.action a = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [π.integratedAction_conjugate I μ a f c hμ, operatorTrace_smul _ _ h.1,
    h.2.2, hInv, ContinuousLinearMap.comp_id]

/-- Conjugation preserving Haar measure preserves the trace of the integrated test. -/
theorem operatorTrace_integratedAction_conjugate_of_map_eq (a : G)
    (hμ : Measure.map (fun x : G => a * x * a⁻¹) μ = μ) (f : ManifoldTestFunction I G)
    (hTrace : IsTraceClass (π.integratedAction I μ f)) :
    operatorTrace (π.integratedAction I μ (conjugateManifoldTest I a f)) =
      operatorTrace (π.integratedAction I μ f) := by
  have hμ' : Measure.map (fun x : G => (a⁻¹)⁻¹ * x * a⁻¹) μ = (1 : ℝ≥0) • μ := by
    simpa only [inv_inv, one_smul] using hμ
  simpa only [inv_inv, NNReal.coe_one, Complex.ofReal_one, one_mul] using
    π.operatorTrace_integratedAction_conjugate I μ a⁻¹ f 1 hμ' hTrace

end IrreducibleUnitaryHilbertRepresentation

end Langlands.Archimedean
