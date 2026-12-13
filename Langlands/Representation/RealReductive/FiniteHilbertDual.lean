import Langlands.Representation.Archimedean.HilbertContinuousDual
import Langlands.Representation.RealReductive.FiniteDimensionalHarishChandraAction
import Langlands.Representation.RealReductive.SingularTranslationFromPrimaryRoundTrips

/-! # The contragredient of a finite-dimensional Hilbert representation -/

noncomputable section

open Langlands.Archimedean Langlands.LinearLieGroup
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (F : HilbertRepresentation.{v, w} G) [FiniteDimensional ℂ F.Space]

namespace HilbertRepresentation

/-- The inverse transpose action on the continuous dual, in finite dimension. -/
def finiteDual : HilbertRepresentation.{v, w} G where
  Space := StrongDual ℂ F.Space
  action := continuousDualRepresentation F.action
  continuous_action := by
    let b := Module.finBasis ℂ F.Space
    let E : StrongDual ℂ F.Space →ₗ[ℂ] (Fin (Module.finrank ℂ F.Space) → ℂ) :=
      LinearMap.pi fun i => (ContinuousLinearMap.apply ℂ ℂ (b i)).toLinearMap
    have hinj : Function.Injective E := by
      intro f g h
      have he : f.toLinearMap = g.toLinearMap := by
        apply b.ext
        intro i
        exact congrFun h i
      exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun he x
    apply (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)).isEmbedding
      |>.continuous_iff.mpr
    apply continuous_pi
    intro i
    change Continuous fun p : G × StrongDual ℂ F.Space => p.2 (F.action p.1⁻¹ (b i))
    exact continuous_snd.clm_apply (F.continuous_action.comp
      (continuous_fst.inv.prodMk continuous_const))

instance : FiniteDimensional ℂ F.finiteDual.Space := by
  change FiniteDimensional ℂ (StrongDual ℂ F.Space)
  infer_instance

end HilbertRepresentation

namespace RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] (R : RealReductiveGroup A G)

local notation "V" => harishChandraSpace R F.toFrechet
local notation "D" => harishChandraSpace R F.finiteDual.toFrechet
local notation "e" => R.finiteDimensionalHarishChandraEquiv F
local notation "eD" => R.finiteDimensionalHarishChandraEquiv F.finiteDual
local notation "HC" => GKModule.ofHilbertRepresentation R

/-- Evaluation gives the algebraic duality on Harish-Chandra spaces. -/
def finiteDualHarishChandraEquiv : D ≃ₗ[ℂ] Module.Dual ℂ V :=
  (eD).trans ((LinearMap.toContinuousLinearMap.symm :
    StrongDual ℂ F.Space ≃ₗ[ℂ] Module.Dual ℂ F.Space).trans (e).dualMap)

set_option maxHeartbeats 800000 in
private theorem finiteDualHarishChandraEquiv_real (l : D) (x : V) (X : R.lieAlgebra) :
    R.finiteDualHarishChandraEquiv F (((HC) F.finiteDual).lieAction (1 ⊗ₜ[ℝ] X) l) x =
      -R.finiteDualHarishChandraEquiv F l (((HC) F).lieAction (1 ⊗ₜ[ℝ] X) x) := by
  let f : StrongDual ℂ F.Space := eD l
  have h₁ := hasDerivAt_action_exp_smul F.finiteDual (hasLieDerivativeFrechet_dπ
    (isHarishChandraModuleOf_harishChandra R F.finiteDual.toFrechet) X l) 0
  have h₂ := hasDerivAt_action_exp_smul F (hasLieDerivativeFrechet_dπ
    (isHarishChandraModuleOf_harishChandra R F.toFrechet) (-X) x) 0
  rw [zero_smul, R.exp_zero, map_one] at h₁ h₂
  have h₃ := ((ContinuousLinearMap.apply ℂ ℂ (e x)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h₁
  have h₄ := (f.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h₂
  erw [TensorProduct.tmul_neg, map_neg, LinearMap.neg_apply] at h₄
  apply h₃.unique
  change HasDerivAt (fun t : ℝ => f (F.action (R.exp (t • X))⁻¹ (e x))) _ 0
  simp_rw [← R.exp_neg, ← smul_neg]
  change HasDerivAt _ (f (-e (((HC) F).lieAction (1 ⊗ₜ[ℝ] X) x))) 0 at h₄
  rw [map_neg] at h₄
  exact h₄

set_option maxHeartbeats 800000 in
/-- The canonical module of the inverse transpose is the algebraic contragredient. -/
theorem isEquivalent_finiteDual :
    letI : FiniteDimensional ℂ F.toFrechet.Space := ‹FiniteDimensional ℂ F.Space›
    ((HC) F.finiteDual).IsEquivalent ((HC) F).finiteDual := by
  let : FiniteDimensional ℂ F.toFrechet.Space := ‹FiniteDimensional ℂ F.Space›
  refine ⟨R.finiteDualHarishChandraEquiv F, ?_, ?_⟩
  · intro k l
    apply LinearMap.ext
    intro x
    change (show StrongDual ℂ F.Space from
      (harishChandraKAction R F.finiteDual.toFrechet k l).val) x.val =
        (show StrongDual ℂ F.Space from l.val) (harishChandraKAction R F.toFrechet k⁻¹ x).val
    erw [(isHarishChandraModuleOf_harishChandra R F.finiteDual.toFrechet).1,
      (isHarishChandraModuleOf_harishChandra R F.toFrechet).1]
    rfl
  · intro Y l
    induction Y using TensorProduct.inductionOn with
    | tmul a X =>
      have ha : (a ⊗ₜ[ℝ] X : R.complexLieAlgebra) = a • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ha, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
      exact congrArg (a • ·) (LinearMap.ext fun x => R.finiteDualHarishChandraEquiv_real F l x X)
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

end RealReductiveGroup
end Langlands.RealReductive
