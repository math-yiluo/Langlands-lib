import Langlands.Representation.Archimedean.HarishChandraRegularCharacterNormalization
import Langlands.Analysis.OperatorTraceFiniteCompression

/-! # Integrated action of tests of finite left translation type -/

noncomputable section

open MeasureTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped ContDiff Manifold Matrix

set_option autoImplicit false

namespace Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  (π : IrreducibleUnitaryHilbertRepresentation G K) (μ : Measure G) [μ.IsHaarMeasure]

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] [LieGroup I ∞ G] in
private theorem integrable_test_smul_action (f : ManifoldTestFunction I G) (v : π.Space) :
    Integrable (fun g => (f : G → ℂ) g • π.action g v) μ := by
  have hv : Continuous (fun g : G => π.action g v) :=
    π.continuous_action.comp (continuous_id.prodMk continuous_const)
  exact (f.contMDiff.continuous.smul hv).integrable_of_hasCompactSupport
    f.hasCompactSupport.smul_right

/-- The integrated representation is linear in the smooth compactly supported test. -/
def integratedActionLinear :
    ManifoldTestFunction I G →ₗ[ℂ] (π.Space →L[ℂ] π.Space) where
  toFun := π.integratedAction I μ
  map_add' f h := by
    ext v
    simp only [add_apply, integratedAction_apply, Submodule.coe_add,
      Pi.add_apply, add_smul,
      integral_add (integrable_test_smul_action I π μ f v)
        (integrable_test_smul_action I π μ h v)]
  map_smul' c f := by
    ext v
    simp only [RingHom.id_apply, smul_apply, integratedAction_apply,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul]

@[simp]
theorem integratedActionLinear_apply (f : ManifoldTestFunction I G) :
    π.integratedActionLinear I μ f = π.integratedAction I μ f :=
  rfl

variable {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ)
  (F : (Fin d → ℂ) →ₗ[ℂ] ManifoldTestFunction I G)
  (hF : ∀ (k : K) (u : Fin d → ℂ),
    F (τ k *ᵥ u) = leftTranslateManifoldTest I (k : G) (F u))

include hF in
/-- The integrated action of a test in a finite left translation type has finite rank. -/
theorem finiteDimensional_range_integratedAction_of_leftType (hτ : Continuous τ)
    (u : Fin d → ℂ) : FiniteDimensional ℂ (π.integratedAction I μ (F u)).toLinearMap.range := by
  let ev : intertwiners π.action K d τ →ₗ[ℂ] π.Space :=
    { toFun := fun T => T.val u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let _ : FiniteDimensional ℂ (intertwiners π.action K d τ) := π.admissible d τ hτ
  apply Submodule.finiteDimensional_of_le (S₂ := ev.range)
  rintro _ ⟨v, rfl⟩
  let atV : (π.Space →L[ℂ] π.Space) →ₗ[ℂ] π.Space :=
    { toFun := fun A => A v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T := atV.comp ((π.integratedActionLinear I μ).comp F)
  refine ⟨⟨T, fun k w => ?_⟩, rfl⟩
  change π.integratedAction I μ (F (τ k *ᵥ w)) v =
    π.action (k : G) (π.integratedAction I μ (F w) v)
  simp only [hF, integratedAction_leftTranslate, ContinuousLinearMap.comp_apply]

include hF in
/-- A test in a continuous finite left translation type acts by a trace-class operator. -/
theorem isTraceClass_integratedAction_of_leftType (hτ : Continuous τ) (u : Fin d → ℂ) :
    IsTraceClass (π.integratedAction I μ (F u)) := by
  let A := π.integratedAction I μ (F u)
  let _ : FiniteDimensional ℂ A.toLinearMap.range :=
    π.finiteDimensional_range_integratedAction_of_leftType I μ τ F hF hτ u
  let _ : CompleteSpace A.toLinearMap.range := FiniteDimensional.complete ℂ _
  change IsTraceClass (A.toLinearMap.range.subtypeL.comp A.rangeRestrict)
  exact (operatorTrace_finite_compression A.toLinearMap.range.subtypeL A.rangeRestrict).1

end Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation
