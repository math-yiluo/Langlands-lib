import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationProjection

/-! # Tensor translation of a real segment pair -/
set_option autoImplicit false

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic.ComplexPlaceParameter

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open VoganThetaParabolic
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped TensorProduct

section

variable {K L : Type} [Group K] [TopologicalSpace K] [LieRing L] [LieAlgebra ℂ L]
  {A : HarishChandraPair K L} (hOne : ∀ γ a, A.IsTangent γ a → γ 0 = 1)
  (D Y Z : ModuleRep.{0,0,0} A)

private theorem leftTensor_intertwines (f : Y.Space →ₗ[ℂ] Z.Space) (hf : Y.Intertwines Z f) :
    (D.tensorProduct Y hOne).Intertwines (D.tensorProduct Z hOne) (f.lTensor D.Space) := by
  constructor
  · intro k z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      change f.lTensor D.Space (tensorKRepresentation D.groupAction Y.groupAction k (x ⊗ₜ[ℂ] y)) =
        tensorKRepresentation D.groupAction Z.groupAction k (f.lTensor D.Space (x ⊗ₜ[ℂ] y))
      rw [tensorKRepresentation_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        tensorKRepresentation_tmul, hf.1]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro a z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      change f.lTensor D.Space (tensorLieAction D.lieAction Y.lieAction a (x ⊗ₜ[ℂ] y)) =
        tensorLieAction D.lieAction Z.lieAction a (f.lTensor D.Space (x ⊗ₜ[ℂ] y))
      simp only [tensorLieAction_tmul, map_add, LinearMap.lTensor_tmul]
      rw [hf.2]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]

private def untwistLine (l : D.Space ≃ₗ[ℂ] ℂ) : (D.Space ⊗[ℂ] Z.Space) ≃ₗ[ℂ] Z.Space :=
  (TensorProduct.congr l (LinearEquiv.refl ℂ Z.Space)).trans (TensorProduct.lid ℂ Z.Space)

private theorem untwistLine_lie (l : D.Space ≃ₗ[ℂ] ℂ) (β : L →ₗ⁅ℂ⁆ ℂ)
    (hD : ∀ X x, D.lieAction X x = β X • x) (X : L) (v : D.Space ⊗[ℂ] Z.Space) :
    untwistLine D Z l (tensorLieAction D.lieAction Z.lieAction X v) =
      translationScalarTwist Z.lieAction β X (untwistLine D Z l v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    change _ = Z.lieAction X (l x • y) + β X • l x • y
    rw [tensorLieAction_tmul, map_add, hD, ← TensorProduct.smul_tmul', map_smul]
    change β X • l x • y + l x • Z.lieAction X y = _
    rw [map_smul, add_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem untwistLine_range (l : D.Space ≃ₗ[ℂ] ℂ) (f : Y.Space →ₗ[ℂ] Z.Space) :
    LinearMap.range ((untwistLine D Z l).toLinearMap.comp (f.lTensor D.Space)) =
      LinearMap.range f := by
  have h : (untwistLine D Z l).toLinearMap.comp (f.lTensor D.Space) =
      f.comp (untwistLine D Y l).toLinearMap := by
    ext x y
    change l x • f y = f (l x • y)
    rw [map_smul]
  rw [h, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    (untwistLine D Y l).surjective)]

end

variable {n p m r s k : ℕ} (B : BlockShape n)
  (E : RealSegmentStringIndex r s ≃ (Fin n ⊕ Fin k))
variable (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (c : Fin B.length → ℂ)
  (S T : TranslationSubset n p) (pad : Fin k → ℝ) (b b' t u a' : ℝ)
  (D Y : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ)
  (H₀ X : ModuleRep.{0,0,0} (glReal n).harishChandraPair)

local notation "F" => realTranslationTensorPair n p m σ hσ
local notation "W" => Q.restrictCoefficient F
local notation "v₀" => (fun _ : Fin m => (S, T))
local notation "χ" => realPairedNormalizedCharacter σ hσ (realSegmentTranslationParameter B c v₀)
local notation "hOne" => (fun _ _ h => Q.intermediateTangent_one h)

/-- Translation of a witnessed induction from a line by the finite tensor,
using a parabolic realization of its extremal line. -/
def RealSegmentTensorProjectionStatement : Prop :=
  RealSegmentTranslationData (m := m) B E e σ hσ Q hQ α c S T pad b b' t u a' →
  Nonempty (D.Space ≃ₗ[ℂ] ℂ) → (∀ A x, D.lieAction A x = α (Q.projection A) • x) →
  (∃ f : Y.Space →ₗ[ℂ] (W).Space, Y.Intertwines W f ∧ Function.Injective f ∧
    LinearMap.range f = realSegmentExtremalSubspace (m := m) S T) →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j D X →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j (D.tensorProduct Y hOne) H₀ →
  RealSegmentCentralProjection χ H₀
    (X.tensorProduct F (fun _ _ h => (show (glReal n).IsPairTangent _ _ from h).1))

set_option maxHeartbeats 1600000 in
theorem realSegmentTensorProjection :
    RealSegmentTensorProjectionStatement (m := m) B E e σ hσ Q hQ α c S T pad b b' t u a'
      D Y j H₀ X := by
  rintro hdata ⟨l⟩ hD ⟨f, hf, hinj, hrange⟩ hX hH
  have hfull := thetaParabolicTensor _ _ (glReal n) Q j D X F hX
  exact realSegmentTranslationProjection B E e σ hσ Q hQ α c S T pad b b' t u a'
    (D.tensorProduct Y hOne) (D.tensorProduct W hOne) (f.lTensor D.Space)
    (untwistLine D W l).toLinearMap j H₀ _ hdata (leftTensor_intertwines (A := Q.parabolicPair) hOne D Y W f hf)
    (Module.Flat.lTensor_preserves_injective_linearMap f hinj) (untwistLine D W l).injective
    (untwistLine_lie D W l (α.comp Q.projection) hD)
    ((untwistLine_range D Y W l f).trans hrange) hH hfull

variable (he : ∀ i, e (σ i) = -e i) (hST : Disjoint S.val T.val)
  (hOrder : ∀ i j, e j ≤ e i → translationExtremalGrade S T j ≤ translationExtremalGrade S T i)
local notation "C" => realSegmentExtremalCoefficient (m := m) σ hσ e he Q hQ S T hST hOrder

/-- Use the restricted action on the extremal subspace itself. -/
theorem realSegmentTensorProjection_extremal
    (hdata : RealSegmentTranslationData (m := m) B E e σ hσ Q hQ α c S T pad b b' t u a')
    (hl : Nonempty (D.Space ≃ₗ[ℂ] ℂ)) (hD : ∀ A x, D.lieAction A x = α (Q.projection A) • x)
    (hX : IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j D X)
    (hH : IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j
      (D.tensorProduct C hOne) H₀) :
    RealSegmentCentralProjection χ H₀
      (X.tensorProduct F (fun _ _ h => (show (glReal n).IsPairTangent _ _ from h).1)) := by
  apply realSegmentTensorProjection (m := m) B E e σ hσ Q hQ α c S T pad b b' t u a'
    D C j H₀ X hdata hl hD _ hX hH
  let L := realSegmentExtremalSubspace (m := m) S T
  exact ⟨L.subtype, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, L.subtype_injective, L.range_subtype⟩

#check RealSegmentTensorProjectionStatement

end Langlands.NormalizedIntertwining.Archimedean
