import Langlands.Stabilization.Local.WeightedReal.GermEvaluation
import Langlands.Stabilization.Local.WeightedReal.LogGermsProof

/-! # Evaluation of lifts of logarithmic germ tensors

The first part proves `GermEvaluationStatement` from `LogProductStatement`; the
final theorem combines it with the theorem `logProduct`. -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} {D : Type*} [AddCommGroup D] [Module ℂ D]

/-- Evaluating a lift of a pure tensor `v ⊗ d` at `H` gives `v(H) • d`. -/
@[simp] theorem evalLift_tmul (H : regular R a) (v : logFunctions R a) (d : D) :
    evalLift R a D H (v ⊗ₜ[ℂ] d) = (v : regular R a → ℂ) H • d := rfl

/-- A tensor whose first factors are weakly vanishing evaluates to a vector error,
and every linear test with logarithmic values turns its evaluation into an element
of `weakKernel`. -/
private theorem evaluation_of_error (hprod : LogProductStatement R a)
    (w : weakKernel R a ⊗[ℂ] D) :
    (fun H => evalLift R a D H ((weakKernel R a).subtype.rTensor D w)) ∈
        weakVectorErrors R a D ∧
      ∀ L : D →ₗ[ℂ] logFunctions R a, ∃ u : weakKernel R a,
        (((u : logFunctions R a) : regular R a → ℂ)) =
          fun H => (L (evalLift R a D H ((weakKernel R a).subtype.rTensor D w)) :
            regular R a → ℂ) H := by
  induction w using TensorProduct.inductionOn with
  | tmul v d =>
    refine ⟨Submodule.subset_span ⟨v, d, rfl⟩, fun L =>
      ⟨⟨(v : logFunctions R a) * L d, hprod _ (L d) v.property⟩, ?_⟩⟩
    funext H
    simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, evalLift_tmul, map_smul]
    rfl
  | add x y hx hy =>
    refine ⟨?_, fun L => ?_⟩
    · simp only [map_add]
      exact (weakVectorErrors R a D).add_mem hx.1 hy.1
    · obtain ⟨u, hu⟩ := hx.2 L
      obtain ⟨u', hu'⟩ := hy.2 L
      refine ⟨u + u', ?_⟩
      funext H
      have hu₁ := congrFun hu H
      have hu₂ := congrFun hu' H
      simp only [map_add, Submodule.coe_add, Subalgebra.coe_add, Pi.add_apply] at hu₁ hu₂ ⊢
      rw [hu₁, hu₂]

set_option synthInstance.maxHeartbeats 100000 in
/-- `GermEvaluationStatement` follows from `LogProductStatement`. -/
theorem germEvaluation_of_logProduct (hprod : LogProductStatement R a) :
    GermEvaluationStatement R a D := by
  refine ⟨LinearMap.rTensor_surjective D (weakKernel R a).mkQ_surjective, ?_⟩
  intro z z' h
  have hzero : z - z' ∈ LinearMap.ker ((weakKernel R a).mkQ.rTensor D) := by
    change toTensorGerm R a D (z - z') = 0
    rw [map_sub, h, sub_self]
  rw [rTensor_mkQ] at hzero
  obtain ⟨w, hw⟩ := hzero
  obtain ⟨hvec, htest⟩ := evaluation_of_error hprod w
  have hev (H : regular R a) :
      evalLift R a D H ((weakKernel R a).subtype.rTensor D w) =
        evalLift R a D H z - evalLift R a D H z' := by
    rw [hw, map_sub]
  refine ⟨?_, fun L => ?_⟩
  · simpa only [hev] using hvec
  · obtain ⟨u, hu⟩ := htest L
    have hweak : WeaklyZero R a ((u : logFunctions R a) : regular R a → ℂ) := u.property
    rw [hu] at hweak
    unfold WeaklyEquivalent
    convert hweak using 1
    funext H
    simp only [hev, map_sub, Pi.sub_apply, Subalgebra.coe_sub]

/-- MW V.6.2, p. 565: lifts of tensors of logarithmic germs exist, and their
evaluations are independent of the lift up to vector errors and, after linear tests
with logarithmic values, up to weak equivalence. -/
theorem germEvaluation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E)
    (D : Type*) [AddCommGroup D] [Module ℂ D] : GermEvaluationStatement R a D :=
  germEvaluation_of_logProduct (logProduct R a)

end Langlands.Stabilization.Local.WeightedReal.LogGerms
