import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalAttachAction

/-! # Degree zero in the separated tensor -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric LeviTensor
open Langlands.Algebra Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (u : TranslationFrame n) (m : ℕ) (b : Block ℝ n)
local notation "H" => u.pair 0 m
local notation "I" => TranslationTensorIndex n 0 m

private theorem degree_zero_lie (X : (glReal n).complexLieAlgebra) : (H).lieAction X = 0 := by
  induction X using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy,zero_add]
  | tmul z x =>
    have he : z ⊗ₜ[ℝ] x = z • realBlockDirection x.val := by
      rw [realBlockDirection,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [he,map_smul]
    have h : (H).lieAction (realBlockDirection x.val) = 0 :=
      LinearMap.ext (u.derivative_degree_zero m x.val)
    rw [h,smul_zero]

private theorem degree_zero_unique (x y : I) : x = y := by
  have h (a b : TranslationSubset n 0) : a = b := by
    apply Subtype.ext
    exact (Finset.card_eq_zero.mp a.property).trans (Finset.card_eq_zero.mp b.property).symm
  exact funext fun _ => Prod.ext (h _ _) (h _ _)

/-- The compact embedding in degree zero is onto, and a scalar central action
on the original block is scalar on the full tensor with that coefficient. -/
def RealDiagonalZeroBlockStatement : Prop :=
  (∃ j : b.KFinite →ₗ[ℂ] ↥b.KFinite ⊗[ℂ] (H).Space, Function.Bijective j ∧
    ∀ (a : unitaryCompact ℝ n) v, j (b.gkRep (unitaryCompactMatrix ℝ _ a) v) =
      TensorProduct.map (b.gkRep (unitaryCompactMatrix ℝ _ a)) ((H).groupAction (realCompactMap _ a)) (j v)) ∧
  ∀ (z : (glReal n).envelopingCenter) (r : ℂ),
    (∀ v, lift ℂ (realBlockPairModule b).lieAction z.val v = r • v) →
    ∀ v, lift ℂ (lieTensorRepresentation (realBlockPairModule b).lieAction (H).lieAction) z.val v = r • v

theorem realDiagonalZeroBlock : RealDiagonalZeroBlockStatement u m b := by
  let idx : I := fun _ => (⟨∅,rfl⟩,⟨∅,rfl⟩)
  let t : I → ℂ := fun _ => 1
  let j := (TensorProduct.mk ℂ (↥b.KFinite) (I → ℂ)).flip t
  have hj (x : b.KFinite) : j x = x ⊗ₜ[ℂ] t := rfl
  have hs : Function.Surjective j := by
    intro v
    induction v using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a+b,map_add _ _ _⟩
    | tmul x y =>
      refine ⟨y idx • x,?_⟩
      rw [hj,TensorProduct.smul_tmul]
      have he : y idx • t = y := by
        funext a
        simp only [Pi.smul_apply, t, smul_eq_mul, mul_one]
        exact congrArg y (degree_zero_unique m idx a)
      rw [he]
  constructor
  · refine ⟨j,⟨?_,hs⟩,?_⟩
    · let r := (TensorProduct.rid ℂ (↥b.KFinite)).toLinearMap.comp
        (LinearMap.lTensor (↥b.KFinite) (LinearMap.proj idx : (I → ℂ) →ₗ[ℂ] ℂ))
      apply Function.LeftInverse.injective (g := r)
      intro x
      rw [hj, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
      exact one_smul ℂ _
    · intro a x
      change j (b.gkRep (unitaryCompactMatrix ℝ n a) x) =
        TensorProduct.map (b.gkRep (unitaryCompactMatrix ℝ n a)) (u.action 0 m a.val) (j x)
      rw [hj,hj,TensorProduct.map_tmul,u.action_degree_zero]
  · intro z r hz v
    obtain ⟨x,rfl⟩ := hs v
    let R := (realBlockPairModule b).lieAction
    let G := lieTensorRepresentation R (H).lieAction
    have he (X) (y) : j (R X y) = G X (j y) := by
      rw [hj,hj,lieTensorRepresentation_tmul,degree_zero_lie,LinearMap.zero_apply,
        TensorProduct.tmul_zero,add_zero]
    rw [← lift_apply_map_of_intertwines R G j he,hz,map_smul]

#check RealDiagonalZeroBlockStatement
end Langlands.NormalizedIntertwining.Archimedean
