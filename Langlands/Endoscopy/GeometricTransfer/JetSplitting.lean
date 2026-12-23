import Langlands.Endoscopy.GeometricTransfer.JetEquations

/-! # Continuous splitting of injections between closed coefficient spaces -/

noncomputable section
open Topology Module
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.JetModel
open JetDual

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (P : JetModel X) (Q : JetModel Y)
  (s : (P.Space →L[ℂ] ℂ) →ₗ[ℂ] (Q.Space →L[ℂ] ℂ))

private def evaluateAt (y : Q.Space) : Dual ℂ (P.Space →L[ℂ] ℂ) where
  toFun f := s f y
  map_add' f g := by rw [map_add]; rfl
  map_smul' a f := by rw [map_smul]; rfl

private def realizeAt (y : Q.Space) : P.Space :=
  (P.realized (P.evaluateAt Q s y)).choose

private theorem realizeAt_apply (y : Q.Space) (f : P.Space →L[ℂ] ℂ) :
    f (P.realizeAt Q s y) = s f y :=
  (P.realized (P.evaluateAt Q s y)).choose_spec f

theorem ext_forms (x x' : P.Space) (h : ∀ f : P.Space →L[ℂ] ℂ, f x = f x') : x = x' := by
  apply P.closed.injective
  funext i
  exact h ((ContinuousLinearMap.proj i).comp P.coeff)

/-- Every algebraic map of continuous duals is induced by a continuous
linear map of the coefficient spaces in the opposite direction. -/
def preadjoint : Q.Space →L[ℂ] P.Space where
  toFun := P.realizeAt Q s
  map_add' x y := by
    apply P.ext_forms
    intro f
    rw [P.realizeAt_apply, map_add, map_add, P.realizeAt_apply, P.realizeAt_apply]
  map_smul' c x := by
    apply P.ext_forms
    intro f
    rw [P.realizeAt_apply, map_smul, RingHom.id_apply, map_smul, P.realizeAt_apply]
  cont := by
    apply P.closed.isInducing.continuous_iff.mpr
    apply continuous_pi
    intro i
    let f := (ContinuousLinearMap.proj i).comp P.coeff
    exact (s f).continuous.congr fun y => (P.realizeAt_apply Q s y f).symm

theorem preadjoint_apply (y : Q.Space) (f : P.Space →L[ℂ] ℂ) :
    f (P.preadjoint Q s y) = s f y := P.realizeAt_apply Q s y f

theorem pull_preadjoint : pull (P.preadjoint Q s) = s := by
  apply LinearMap.ext
  intro f
  apply ContinuousLinearMap.ext
  intro y
  exact P.preadjoint_apply Q s y f

variable (L : P.Space →L[ℂ] Q.Space)

theorem exists_retraction (hinj : Function.Injective L) :
    ∃ M : Q.Space →L[ℂ] P.Space, Function.LeftInverse M L := by
  obtain ⟨r, hr⟩ := (pull L).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (pull_surjective P.realized L hinj))
  refine ⟨P.preadjoint Q r, fun x => P.ext_forms _ _ fun f => ?_⟩
  rw [P.preadjoint_apply]
  exact DFunLike.congr_fun (DFunLike.congr_fun hr f) x

theorem closedEmbedding (hinj : Function.Injective L) : IsClosedEmbedding L := by
  let : T2Space Q.Space := T2Space.of_injective_continuous Q.closed.injective Q.coeff.continuous
  obtain ⟨M, hM⟩ := P.exists_retraction Q L hinj
  exact hM.isClosedEmbedding M.continuous L.continuous

/-- Identify the source with the range in its subspace topology. -/
def equivRange (hinj : Function.Injective L) :
    P.Space ≃L[ℂ] LinearMap.range L.toLinearMap where
  toLinearEquiv := LinearEquiv.ofInjective L.toLinearMap hinj
  continuous_toFun := L.continuous.subtype_mk _
  continuous_invFun := by
    apply (P.closedEmbedding Q L hinj).isInducing.continuous_iff.mpr
    let e := LinearEquiv.ofInjective L.toLinearMap hinj
    exact continuous_subtype_val.congr fun y => congrArg Subtype.val (e.apply_symm_apply y).symm

theorem equivRange_apply (hinj : Function.Injective L) (x : P.Space) :
    (P.equivRange Q L hinj x).val = L x := rfl

end Langlands.Endoscopy.GeometricTransfer.JetModel
