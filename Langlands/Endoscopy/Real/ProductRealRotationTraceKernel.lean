import Langlands.Endoscopy.Real.ProductRealRotationTraceNormalization

/-! # Cancelling the reflection in a pair of twisted integrated operators -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open Analysis.OperatorIdeals
open scoped RealReductive

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {α : ℤˣ →* MulAut G} {π : HilbertRepresentation.{v,w} G} (U : UnitaryLift α π)
  (ha : Continuous (α (-1) : G → G))

local notation "J" => U.action (inr (-1))

namespace UnitaryLift

omit [IsTopologicalGroup G] in
theorem component_sq : J * J = 1 := by
  rw [← map_mul,← map_mul,Int.units_mul_self,map_one,map_one]

omit [IsTopologicalGroup G] in
theorem component_intertwines (g : G) : J * π.action g = π.action (α (-1) g) * J := by
  have hr (x : G) : U.action (inl x) = π.action x := DFunLike.congr_fun U.restrict x
  rw [← hr,← hr,← map_mul,← map_mul,inl_aut,map_inv,inv_mul_cancel_right]

theorem integrated_intertwines (f : TestFunction R 1) :
    J * integratedOperator π μ f = integratedOperator (π.comap (α (-1)).toMonoidHom ha) μ f * J := by
  apply ContinuousLinearMap.ext
  intro x
  change J (integratedOperator π μ f x) = integratedOperator (π.comap (α (-1)).toMonoidHom ha) μ f (J x)
  rw [integratedOperator_apply,integratedOperator_apply,← (J).integral_comp_comm
    (integrable_testFunction_action π μ f x)]
  apply integral_congr_ae
  filter_upwards with g
  rw [map_smul]
  exact congrArg (fun y : π.Space => f.val g • y) (DFunLike.congr_fun (U.component_intertwines g) x)

/-- The integrated test followed on the right by the negative component operator. -/
def negativeOperator (U : UnitaryLift α π) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (f : TestFunction R 1) : π.Space →L[ℂ] π.Space := integratedOperator π μ f * U.action (inr (-1))

theorem cancel_components (f k : TestFunction R 1) (g : G) :
    π.action g⁻¹ * U.negativeOperator μ k * π.action g * U.negativeOperator μ f =
      π.action g⁻¹ * integratedOperator π μ k * π.action (α (-1) g) * integratedOperator (π.comap (α (-1)).toMonoidHom ha) μ f := by
  simp only [negativeOperator,← mul_assoc]
  rw [mul_assoc _ (J) (π.action g),component_intertwines,← mul_assoc,
    mul_assoc _ (J) (integratedOperator π μ f),integrated_intertwines U ha,
    ← mul_assoc,mul_assoc _ (J) (J),component_sq,mul_one]

end UnitaryLift

namespace Frame
open EllipticPlanes CM Parameter Weil.Archimedean
variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape}
  {F : Frame R 𝔥 P s} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  (X : F.OrientedClasses.{u,v,w} μ φ) (V : UnitaryLift α X.out.val)

theorem negativeOperator_trace (f : TestFunction R 1) :
    IsTraceClass (V.negativeOperator μ f) ∧ operatorTrace (V.negativeOperator μ f) = orientedTrace X V (-1) f := by
  obtain ⟨T,hT,ht,h⟩ := orientedTrace_spec X V (-1) f
  have he : V.negativeOperator μ f = T := ContinuousLinearMap.ext fun x => (h x).2.symm
  rw [he]
  exact ⟨hT,ht⟩

/-- The trace of an ordinary operator product on the original representation space. -/
def traceKernel (ha : Continuous (α (-1) : G → G)) (X : F.OrientedClasses.{u,v,w} μ φ)
    (f k : TestFunction R 1) (g : G) : ℂ :=
  operatorTrace (X.out.val.action g⁻¹ * integratedOperator X.out.val μ k * X.out.val.action (α (-1) g) *
    integratedOperator (X.out.val.comap (α (-1)).toMonoidHom ha) μ f)

theorem traceKernel_eq (f k : TestFunction R 1) (g : G) :
    traceKernel ha X f k g = operatorTrace (X.out.val.action g⁻¹ * V.negativeOperator μ k *
      X.out.val.action g * V.negativeOperator μ f) := by
  rw [V.cancel_components ha]
  rfl

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
