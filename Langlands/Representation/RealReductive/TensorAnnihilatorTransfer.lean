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

private theorem tensorEvaluation_map_lmul (d : L →ₗ⁅ℂ⁆ Module.End ℂ M)
    (m : M) (a : U) (t : U ⊗[ℂ] F) :
    TensorProduct.map (envelopingEvaluation d m) LinearMap.id
        (TensorProduct.map (Algebra.lmul ℂ U a) LinearMap.id t) =
      TensorProduct.map (lift ℂ d a) LinearMap.id
        (TensorProduct.map (envelopingEvaluation d m) LinearMap.id t) := by
  have h : (envelopingEvaluation d m).comp (Algebra.lmul ℂ U a) =
      (lift ℂ d a).comp (envelopingEvaluation d m) := by
    ext u
    change lift ℂ d (a * u) m = lift ℂ d a (lift ℂ d u m)
    rw [map_mul, Module.End.mul_apply]
  rw [TensorProduct.map_map, TensorProduct.map_map, LinearMap.id_comp, h]

private theorem tensorEvaluation_sum_mul (d : L →ₗ⁅ℂ⁆ Module.End ℂ M)
    (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) {I : Type*} (s : Finset I) (a u : I → U)
    (m : M) (f : F) :
    TensorProduct.map (envelopingEvaluation d m) LinearMap.id
        (∑ i ∈ s, TensorProduct.map (Algebra.lmul ℂ U (a i)) LinearMap.id
          (lift ℂ (tensorLieAction leftRegularLieAction dF) (u i) (1 ⊗ₜ[ℂ] f))) =
      (∑ i ∈ s, TensorProduct.map (lift ℂ d (a i)) LinearMap.id *
        lift ℂ (tensorLieAction d dF) (u i) : Module.End ℂ (M ⊗[ℂ] F)) (m ⊗ₜ[ℂ] f) := by
  simp only [map_sum, LinearMap.sum_apply, tensorEvaluation_map_lmul,
    tensorEvaluation_lift, Module.End.mul_apply]

/-- A polynomial expression in actions on the first factor and diagonal actions
that vanishes on a jointly faithful family vanishes on every first factor. -/
theorem tensorLift_sum_mul_eq_zero_of_faithful_family
    {J : Type*} {M' : J → Type*} [∀ j, AddCommGroup (M' j)] [∀ j, Module ℂ (M' j)]
    (dM : ∀ j, L →ₗ⁅ℂ⁆ Module.End ℂ (M' j))
    (hfaith : ∀ a : U, (∀ j, lift ℂ (dM j) a = 0) → a = 0)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    {I : Type*} (s : Finset I) (a u : I → U)
    (hkill : ∀ j, ∑ i ∈ s,
      TensorProduct.map (lift ℂ (dM j) (a i)) LinearMap.id *
        lift ℂ (tensorLieAction (dM j) dF) (u i) = 0) :
    ∑ i ∈ s, TensorProduct.map (lift ℂ dV (a i)) LinearMap.id *
      lift ℂ (tensorLieAction dV dF) (u i) = 0 := by
  classical
  let b := Module.Free.chooseBasis ℂ F
  apply TensorProduct.ext'
  intro v f
  let t : U ⊗[ℂ] F := ∑ i ∈ s, TensorProduct.map (Algebra.lmul ℂ U (a i)) LinearMap.id
    (lift ℂ (tensorLieAction leftRegularLieAction dF) (u i) (1 ⊗ₜ[ℂ] f))
  have hCoeff (i : Module.Free.ChooseBasisIndex ℂ F) :
      TensorProduct.equivFinsuppOfBasisRight b t i = 0 := by
    apply hfaith
    intro j
    apply LinearMap.ext
    intro m
    change envelopingEvaluation (dM j) m (TensorProduct.equivFinsuppOfBasisRight b t i) = 0
    have h := tensorEvaluation_sum_mul (dM j) dF s a u m f
    rw [hkill j, LinearMap.zero_apply] at h
    change TensorProduct.map (envelopingEvaluation (dM j) m) LinearMap.id t = 0 at h
    have he := congrArg (fun y : M' j ⊗[ℂ] F => TensorProduct.equivFinsuppOfBasisRight b y i) h
    simpa only [tensorBasisCoord_map, map_zero, Finsupp.zero_apply] using he
  have ht : t = 0 := by
    apply (TensorProduct.equivFinsuppOfBasisRight b).injective
    ext i
    rw [hCoeff, map_zero, Finsupp.zero_apply]
  change (∑ i ∈ s, TensorProduct.map (lift ℂ dV (a i)) LinearMap.id *
    lift ℂ (tensorLieAction dV dF) (u i) : Module.End ℂ (V ⊗[ℂ] F)) (v ⊗ₜ[ℂ] f) = 0
  rw [← tensorEvaluation_sum_mul dV dF s a u v f]
  change TensorProduct.map (envelopingEvaluation dV v) LinearMap.id t = 0
  rw [ht, map_zero]

end Langlands.RealReductive
