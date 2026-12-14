import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCompactEvaluation
import Langlands.Representation.RealReductive.Vogan.CoinductionTensor
import Langlands.Representation.RealReductive.PairCompatibleProof

/-! # Lifting normalized compact slices with a finite tensor factor -/
set_option autoImplicit false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear LeviTensor
open scoped TensorProduct
open private tensorEvaluation_group from Langlands.Representation.RealReductive.Vogan.PairModuleTensorAdjunction
open private tensorEvaluation_rTensor from Langlands.Representation.RealReductive.Vogan.CoinductionTensor

variable {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)
  (X F : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
local notation "R" => glReal N
local notation "V" => realInducedPairModule π s
local notation "c" => realInducedEvaluation π s
local notation "L" => realCompactLeviMap B
local notation "A" => kFiniteLeviProduct π

/-- Diagonal action of the compact Levi on the tensor coefficient. -/
abbrev realLeviTensorAction :=
  tensorKRepresentation (compactLeviProductRep π) (F.groupAction.comp L)

private theorem evaluate_levi [FiniteDimensional ℂ F.Space] (q : leviCompact ℝ B)
    (z : A ⊗[ℂ] F.Space) (ℓ : Module.Dual ℂ F.Space) :
    tensorDualEvaluationEquiv A F.Space (realLeviTensorAction π F q z) (F.groupAction.dual (L q) ℓ) =
      compactLeviProductRep π q (tensorDualEvaluationEquiv A F.Space z ℓ) := by
  induction z using TensorProduct.inductionOn with
  | tmul v w =>
    rw [realLeviTensorAction, tensorKRepresentation_tmul, tensorDualEvaluationEquiv_tmul,
      tensorDualEvaluationEquiv_tmul, map_smul]
    change ℓ (F.groupAction (L q)⁻¹ (F.groupAction (L q) w)) • _ = _
    rw [F.groupAction.inv_self_apply]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

variable (t : X.Space →ₗ[ℂ] ↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space)

/-- Compact lifting for a tensor of block induction with a finite pair module. -/
def RealCompactTensorEvaluationStatement [FiniteDimensional ℂ F.Space] : Prop :=
  (∀ q x, t (X.groupAction (L q) x) = realLeviTensorAction π F q (t x)) →
  ∃ g : X.Space →ₗ[ℂ] (V).Space ⊗[ℂ] F.Space,
    (∀ k x, g (X.groupAction k x) = tensorKRepresentation (V).groupAction F.groupAction k (g x)) ∧
    ((c).rTensor F.Space).comp g = t

set_option maxHeartbeats 1500000 in
theorem realCompactTensorEvaluation [FiniteDimensional ℂ F.Space] :
    RealCompactTensorEvaluationStatement π s X F t := by
  intro ht
  let D := F.finiteDual (fun _ _ h => (R).isPairTangent_inv h)
  let U := X.tensorProduct D (fun _ _ h => (show (R).IsPairTangent _ _ from h).1)
  let a : U.Space →ₗ[ℂ] A := TensorProduct.lift ((tensorDualEvaluationEquiv A F.Space).toLinearMap.comp t)
  have ha (x : X.Space) (ℓ : D.Space) : a (x ⊗ₜ[ℂ] ℓ) = tensorDualEvaluationEquiv A F.Space (t x) ℓ := by
    change TensorProduct.lift _ (x ⊗ₜ[ℂ] ℓ) = _
    rw [TensorProduct.lift.tmul]; rfl
  have hak (q : leviCompact ℝ B) (z : U.Space) :
      a (U.groupAction (L q) z) = compactLeviProductRep π q (a z) := by
    change a (tensorKRepresentation X.groupAction D.groupAction (L q) z) = _
    induction z using TensorProduct.inductionOn with
    | tmul x ℓ =>
      rw [tensorKRepresentation_tmul, ha, ha, ht]
      exact evaluate_levi π F q (t x) ℓ
    | add z w hz hw => simp only [map_add, hz, hw]
  obtain ⟨b, hb, hcb⟩ := realCompactEvaluation π s U a hak
  let g := (X.tensorAdjunction V F).symm b
  have hg (x : X.Space) (ℓ : D.Space) :
      b (x ⊗ₜ[ℂ] ℓ) = tensorDualEvaluationEquiv (V).Space F.Space (g x) ℓ := by
    have h := X.tensorAdjunction_tmul V F g x ℓ
    rw [show X.tensorAdjunction V F g = b from Equiv.apply_symm_apply _ _] at h
    exact h
  refine ⟨g, ?_, ?_⟩
  · intro k x
    apply (tensorDualEvaluationEquiv (V).Space F.Space).injective
    apply LinearMap.ext
    intro ℓ
    have h := hb k (x ⊗ₜ[ℂ] (D.groupAction k⁻¹ ℓ))
    change b (tensorKRepresentation X.groupAction D.groupAction k (x ⊗ₜ[ℂ] (D.groupAction k⁻¹ ℓ))) =
      (V).groupAction k (b (x ⊗ₜ[ℂ] (D.groupAction k⁻¹ ℓ))) at h
    rw [tensorKRepresentation_tmul, hg, hg, D.groupAction.self_inv_apply] at h
    rw [tensorEvaluation_group V F]
    exact h
  · apply LinearMap.ext
    intro x
    apply (tensorDualEvaluationEquiv A F.Space).injective
    apply LinearMap.ext
    intro ℓ
    rw [LinearMap.comp_apply, tensorEvaluation_rTensor, ← hg, ← ha]
    exact LinearMap.congr_fun hcb _

#check RealCompactTensorEvaluationStatement
end Langlands.NormalizedIntertwining.Archimedean
