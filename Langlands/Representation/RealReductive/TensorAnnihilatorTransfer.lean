import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.RealReductive.TensoringFunctor
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Transfer of enveloping annihilators under tensor products -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct
open UniversalEnvelopingAlgebra

variable {L M V F : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup F] [Module ℂ F]

local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- The ideal of enveloping elements acting by zero on a Lie algebra module. -/
def envelopingAnnihilator (d : L →ₗ⁅ℂ⁆ Module.End ℂ M) : Ideal U :=
  RingHom.ker (lift ℂ d).toRingHom

private def leftRegularLieAction : L →ₗ⁅ℂ⁆ Module.End ℂ U :=
  (Algebra.lmul ℂ U).toLieHom.comp (ι ℂ)

private def envelopingEvaluation (d : L →ₗ⁅ℂ⁆ Module.End ℂ M) (m : M) : U →ₗ[ℂ] M :=
  (LinearMap.applyₗ (R := ℂ) m).comp (lift ℂ d).toLinearMap

private theorem tensorEvaluation_lift (d : L →ₗ⁅ℂ⁆ Module.End ℂ M)
    (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) (u : U) (m : M) (f : F) :
    TensorProduct.map (envelopingEvaluation d m) LinearMap.id
        (lift ℂ (tensorLieAction leftRegularLieAction dF) u (1 ⊗ₜ[ℂ] f)) =
      lift ℂ (tensorLieAction d dF) u (m ⊗ₜ[ℂ] f) := by
  let T := TensorProduct.map (envelopingEvaluation d m) (LinearMap.id : F →ₗ[ℂ] F)
  have hT (Y : L) : T.comp (tensorLieAction leftRegularLieAction dF Y) =
      (tensorLieAction d dF Y).comp T := by
    apply TensorProduct.ext'
    intro a y
    simp only [T, LinearMap.comp_apply, tensorLieAction_tmul, map_add,
      TensorProduct.map_tmul, LinearMap.id_apply]
    change (lift ℂ d (ι ℂ Y * a) m ⊗ₜ[ℂ] y) +
        (lift ℂ d a m ⊗ₜ[ℂ] dF Y y) =
      (d Y (lift ℂ d a m) ⊗ₜ[ℂ] y) + (lift ℂ d a m ⊗ₜ[ℂ] dF Y y)
    rw [map_mul, lift_ι_apply, Module.End.mul_apply]
  have heval :
      T (1 ⊗ₜ[ℂ] f) = m ⊗ₜ[ℂ] f := by
    change lift ℂ d 1 m ⊗ₜ[ℂ] f = m ⊗ₜ[ℂ] f
    rw [map_one, Module.End.one_apply]
  have h := lift_apply_map_of_intertwines (tensorLieAction leftRegularLieAction dF)
    (tensorLieAction d dF) T (fun Y t => LinearMap.congr_fun (hT Y) t) u (1 ⊗ₜ[ℂ] f)
  rwa [heval] at h

private theorem tensorBasisCoord_map {I : Type*} [DecidableEq I] (b : Module.Basis I ℂ F)
    (g : M →ₗ[ℂ] V) (x : M ⊗[ℂ] F) (i : I) :
    TensorProduct.equivFinsuppOfBasisRight b (TensorProduct.map g LinearMap.id x) i =
      g (TensorProduct.equivFinsuppOfBasisRight b x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul m f => simp
  | add x y hx hy =>
    simp [hx, hy, Finsupp.add_apply]

/-- Inclusion of enveloping annihilators is preserved by tensoring both modules with
the same complex Lie algebra module. -/
theorem tensorLift_kill_of_envelopingAnnihilator_le (dM : L →ₗ⁅ℂ⁆ Module.End ℂ M)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hker : envelopingAnnihilator dM ≤ envelopingAnnihilator dV)
    (u : U) (hu : lift ℂ (tensorLieAction dM dF) u = 0) :
    lift ℂ (tensorLieAction dV dF) u = 0 := by
  classical
  let b := Module.Free.chooseBasis ℂ F
  apply TensorProduct.ext'
  intro v f
  change lift ℂ (tensorLieAction dV dF) u (v ⊗ₜ[ℂ] f) = 0
  let t := lift ℂ (tensorLieAction leftRegularLieAction dF) u (1 ⊗ₜ[ℂ] f)
  have hm (i : Module.Free.ChooseBasisIndex ℂ F) :
      TensorProduct.equivFinsuppOfBasisRight b t i ∈ envelopingAnnihilator dM := by
    apply RingHom.mem_ker.mpr
    apply LinearMap.ext
    intro m
    change envelopingEvaluation dM m (TensorProduct.equivFinsuppOfBasisRight b t i) = 0
    have ht : TensorProduct.map (envelopingEvaluation dM m) LinearMap.id t = 0 := by
      dsimp only [t]
      rw [tensorEvaluation_lift, hu, LinearMap.zero_apply]
    have h := congrArg (fun y : M ⊗[ℂ] F => TensorProduct.equivFinsuppOfBasisRight b y i) ht
    simpa only [tensorBasisCoord_map, map_zero, Finsupp.zero_apply, LinearMap.zero_apply] using h
  rw [← tensorEvaluation_lift dV dF u v f]
  change TensorProduct.map (envelopingEvaluation dV v) LinearMap.id t = 0
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext i
  rw [tensorBasisCoord_map, map_zero, Finsupp.zero_apply]
  exact LinearMap.congr_fun (RingHom.mem_ker.mp (hker (hm i))) v

end Langlands.RealReductive
