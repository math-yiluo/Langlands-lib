import Langlands.Representation.RealReductive.Bridge.ClozelNoncompactCoefficientStatement
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.FiniteDimensionalTensorCharacter
import Langlands.Shimura.Unitary.HarrisUnitaryCoefficientContinuity
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Realization and differential of the finite-dimensional coefficient -/

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Finite coordinates give the same coefficient character and the prescribed
compact and Lie actions on the full space of finite vectors. -/
theorem clozelNoncompactCoefficient : ClozelNoncompactCoefficientStatement := by
  intro n R ht eK eL hk hl W _ _ _ ξK ξ hξ
  let G := (noncompactInvolution n).unitary
  let m := Module.finrank ℂ W
  let b := Module.finBasis ℂ W
  let V := EuclideanSpace ℂ (Fin m)
  let e : W ≃ₗ[ℂ] V := b.equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm
  let r : Representation ℂ G V := (e.conjAlgEquiv ℂ).toAlgHom.toMonoidHom.comp ξK
  let rC : G →* (V →L[ℂ] V) := {
    toFun g := (r g).toContinuousLinearMap
    map_one' := ContinuousLinearMap.ext fun x => LinearMap.congr_fun (map_one r) x
    map_mul' g h := ContinuousLinearMap.ext fun x => LinearMap.congr_fun (map_mul r g h) x }
  have hr (g : G) (x : V) :
      rC g x = e (ξK g (e.symm x)) := rfl
  have hC : IsContinuousRepresentation rC := by
    let c (p : G × V) (i : Fin m) :=
      ∑ j : Fin m, b.coord i (ξK p.1 (b j)) * WithLp.ofLp p.2 j
    have hc : Continuous c := by
      refine continuous_pi fun i => continuous_finsetSum _ fun j _ => Continuous.mul ?_ ?_
      · exact (hξ.continuous_matrixCoefficient (b j) (b.coord i)).comp continuous_fst
      · exact (PiLp.continuous_apply 2 _ j).comp continuous_snd
    have heq : (fun p : G × V => rC p.1 p.2) = fun p => WithLp.toLp 2 (c p) := by
      funext p
      ext i
      rw [hr]
      change b.equivFun (ξK p.1 (e.symm p.2)) i = c p i
      have hsum : e.symm p.2 = ∑ j : Fin m, WithLp.ofLp p.2 j • b j := by
        change b.equivFun.symm (WithLp.ofLp p.2) = _
        exact Module.Basis.equivFun_symm_apply _ _
      rw [hsum, map_sum, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, map_smul]
        exact mul_comm _ _
    unfold IsContinuousRepresentation
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).comp hc
  let F : HilbertRepresentation.{0,0} G := {
    Space := V
    action := rC
    continuous_action := hC }
  have hfd : FiniteDimensional ℂ F.Space := by
    change FiniteDimensional ℂ V
    infer_instance
  have hact (g : G) (x : F.Space) : e.symm (F.action g x) = ξK g (e.symm x) := by
    change e.symm (rC g x) = _
    rw [hr, e.symm_apply_apply]
  let π := harishChandraLieAction R F.toFrechet
  have hHC := isHarishChandraModuleOf_harishChandra R F.toFrechet
  have hspace := R.harishChandraSpace_eq_top_of_finiteDimensional F
  let f : harishChandraSpace R F.toFrechet ≃ₗ[ℂ] W :=
    (LinearEquiv.ofEq _ _ hspace).trans (Submodule.topEquiv.trans e.symm)
  have hf (x : harishChandraSpace R F.toFrechet) : f x = e.symm x.val := rfl
  refine ⟨F, e.symm, _, π, f, hfd, hHC, hact, ?_, hf, ?_, ?_⟩
  · intro g
    exact LinearMap.trace_conj' (ξK g) e
  · intro k x
    rw [hf, hHC.1, hf, hk]
    exact hact k.val x.val
  · have hreal (X : R.lieAlgebra) (x : harishChandraSpace R F.toFrechet) :
        f (π ((1 : ℂ) ⊗ₜ[ℝ] X) x) = ξ (eL ((1 : ℂ) ⊗ₜ[ℝ] X)) (f x) := by
      have he : eL ((1 : ℂ) ⊗ₜ[ℝ] X) = HarrisUnitaryLieAlgebra.mk X.val := by
        apply HarrisUnitaryLieAlgebra.ext
        rw [hl, one_smul]
        rfl
      unfold π
      rw [hf, hHC.2.1, hf, he]
      apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      intro φ
      let ℓ : StrongDual ℂ F.Space := (φ.comp e.symm.toLinearMap).toContinuousLinearMap
      have hd := (hasLieDerivativeFrechet_of_mem x.prop.2 X).hasDerivAt ℓ 1
      have hd' := hξ _ _ (ht X) (e.symm x.val) φ
      have hfun : (fun t : ℝ => ℓ (F.toFrechet.action (1 * R.exp (t • X)) x.val)) =
          fun t => φ (ξK (R.exp (t • X)) (e.symm x.val)) := by
        funext t
        rw [one_mul]
        exact congrArg (fun y => φ y) (hact (R.exp (t • X)) x.val)
      have hu := (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => congrFun hfun.symm t)).unique hd'
      simp only [map_one, one_apply_eq_self] at hu
      rw [map_sub]
      exact sub_eq_zero.mpr hu
    intro X x
    induction X using TensorProduct.inductionOn with
    | tmul z X =>
      rw [TensorProduct.tmul_eq_smul_one_tmul]
      simp only [map_smul, LinearMap.smul_apply]
      exact congrArg (fun y => z • y) (hreal X x)
    | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

end Langlands.RealReductive.Bridge
