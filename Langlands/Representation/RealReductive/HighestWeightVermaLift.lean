import Langlands.Representation.RealReductive.HighestWeightTensorSpectrum
import Langlands.Representation.Archimedean.BGChaseReps

/-! # Maps out of a Verma module and its tensor products -/

noncomputable section

set_option autoImplicit false

open UniversalEnvelopingAlgebra Langlands.Archimedean
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Algebra.HarishChandra

variable {L V F : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
  {H : LieSubalgebra ℂ L} {X : H} {ν : H →ₗ[ℂ] ℂ}

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "J" => (vermaIdeal H X (-ν))
local notation "M" => (U ⧸ J)

section Lift

variable (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (w : V)
  (hk : ∀ x ∈ positiveRootSubmodule H X, d x w = 0)
  (hw : ∀ h : H, d h w = ν h • w)

/-- The homomorphism from a mirror Verma module determined by a vector
satisfying the highest-weight relations. -/
def highestWeightVermaLift (hk : ∀ x ∈ positiveRootSubmodule H X, d x w = 0)
    (hw : ∀ h : H, d h w = ν h • w) : M →ₗ[ℂ] V :=
  let a := (MulOpposite.opLinearEquiv (R := ℂ) («M» := U)).symm.toLinearMap.comp vermaAntipode.toLinearMap
  let f := LinearMap.applyₗ (R := ℂ) w ∘ₗ (lift ℂ d).toLinearMap ∘ₗ a
  (J).liftQ f (by
    have hf (u : U) : f u = lift ℂ d (vermaAntipode u).unop w := rfl
    have hι (x : L) : f (ι ℂ x) = -(d x w) := by
      rw [hf, vermaAntipode_ι, MulOpposite.unop_op, map_neg, LinearMap.neg_apply, lift_ι_apply]
    have hs (c : ℂ) : f (algebraMap ℂ U c) = c • w := by
      rw [hf, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
        AlgHom.commutes, Module.algebraMap_end_apply]
    have hr : ∀ u ∈ f.ker, ∀ b : U, u * b ∈ f.ker := by
      intro u hu b
      rw [LinearMap.mem_ker, hf] at hu ⊢
      rw [map_mul, MulOpposite.unop_mul, map_mul, Module.End.mul_apply, hu, map_zero]
    intro u hu
    rw [← one_mul u]
    refine mul_mem_of_mem_vermaIdeal X (-ν) f.ker hr 1 ?_ ?_ hu
    · intro x hx
      rw [one_mul, LinearMap.mem_ker, hι, hk x hx, neg_zero]
    · intro h
      rw [one_mul, LinearMap.mem_ker, map_sub, hι, hs, hw, LinearMap.neg_apply, neg_smul, sub_self])

theorem highestWeightVermaLift_mkQ (a : U) :
    highestWeightVermaLift d w hk hw ((J).mkQ a) = lift ℂ d (vermaAntipode a).unop w := rfl

theorem highestWeightVermaLift_unit : highestWeightVermaLift d w hk hw ((J).mkQ 1) = w := by
  rw [highestWeightVermaLift_mkQ, map_one, MulOpposite.unop_one, map_one, Module.End.one_apply]

theorem highestWeightVermaLift_lie (Y : L) (m : M) :
    highestWeightVermaLift d w hk hw (highestWeightVermaLieAction H X ν Y m) =
      d Y (highestWeightVermaLift d w hk hw m) := by
  obtain ⟨a, rfl⟩ := (J).mkQ_surjective m
  change highestWeightVermaLift d w hk hw (highestWeightVermaAction H X ν (ι ℂ Y) ((J).mkQ a)) = _
  rw [highestWeightVermaAction_apply_mk, highestWeightVermaLift_mkQ, highestWeightVermaLift_mkQ,
    map_mul, MulOpposite.unop_mul, show (vermaAntipode (vermaAntipode (ι ℂ Y)).unop).unop = ι ℂ Y from
      vermaAntipode_unop_involutive _, map_mul, Module.End.mul_apply,
    lift_ι_apply]

end Lift

open Langlands.RealReductive

section Tensor

variable (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
  (T : F →ₗ[ℂ] V)
  (hk : ∀ x ∈ positiveRootSubmodule H X, BGChase.homLie dF d x T = 0)
  (hw : ∀ h : H, BGChase.homLie dF d h T = ν h • T)

/-- Uncurrying the Verma homomorphism into `Hom(F,V)` gives a map on
the tensor product with `F`. -/
def highestWeightVermaTensorLift
    (hk : ∀ x ∈ positiveRootSubmodule H X, BGChase.homLie dF d x T = 0)
    (hw : ∀ h : H, BGChase.homLie dF d h T = ν h • T) : (M ⊗[ℂ] F) →ₗ[ℂ] V :=
  TensorProduct.lift (highestWeightVermaLift (BGChase.homLie dF d) T hk hw)

theorem highestWeightVermaTensorLift_unit (f : F) :
    highestWeightVermaTensorLift dF d T hk hw ((J).mkQ 1 ⊗ₜ[ℂ] f) = T f := by
  rw [highestWeightVermaTensorLift, TensorProduct.lift.tmul, highestWeightVermaLift_unit]

theorem highestWeightVermaTensorLift_lie (Y : L) (v : M ⊗[ℂ] F) :
    highestWeightVermaTensorLift dF d T hk hw
      (tensorLieAction (highestWeightVermaLieAction H X ν) dF Y v) =
      d Y (highestWeightVermaTensorLift dF d T hk hw v) := by
  induction v using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul m f =>
    let S := highestWeightVermaLift (BGChase.homLie dF d) T hk hw
    change TensorProduct.lift S (highestWeightVermaLieAction H X ν Y m ⊗ₜ[ℂ] f +
      m ⊗ₜ[ℂ] dF Y f) = d Y (S m f)
    rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    have he : S (highestWeightVermaLieAction H X ν Y m) = BGChase.homLie dF d Y (S m) :=
      highestWeightVermaLift_lie _ _ _ _ _ _
    rw [he]
    exact sub_add_cancel (d Y (S m f)) (S m (dF Y f))

/-- A tensor lift is onto as soon as the prescribed map hits a cyclic vector. -/
theorem highestWeightVermaTensorLift_surjective (f : F)
    (hc : cyclicLieSubmodule d (T f) = ⊤) :
    Function.Surjective (highestWeightVermaTensorLift dF d T hk hw) := by
  apply LinearMap.range_eq_top.mp
  rw [← top_le_iff, ← hc]
  apply cyclicLieSubmodule_le_of_stable
  · rintro Y _ ⟨v, rfl⟩
    exact ⟨tensorLieAction (highestWeightVermaLieAction H X ν) dF Y v,
      highestWeightVermaTensorLift_lie dF d T hk hw Y v⟩
  · exact ⟨(J).mkQ 1 ⊗ₜ[ℂ] f, highestWeightVermaTensorLift_unit dF d T hk hw f⟩

end Tensor

end Langlands.Algebra.HarishChandra
