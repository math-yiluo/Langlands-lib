import Langlands.Representation.Archimedean.MatrixAdjointCenter
import Langlands.Representation.RealReductive.ComplexGeneralLinearEnvelopingCenterStatement

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Langlands.Archimedean.ComplexGenericLarge (conjLieB conjLieB_apply)
open Langlands.Algebra.LieEnvelopingEquiv
open Langlands.Algebra.ProductLieEnveloping (map_comp prodEquiv prodEquiv_symm_tmul prodRight)
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Z" => Subalgebra.center ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "env" => Langlands.Algebra.LieEnvelopingEquiv.map

/-- Componentwise inner conjugation preserves the center of the enveloping algebra of
a finite product of complex matrix Lie algebras. -/
theorem matrixFactors_envelopingCenter_fixed {n : ℕ} {I : Type*} [Fintype I]
    (u : (I → Matrix (Fin n) (Fin n) ℂ)ˣ)
    {z : U (I → Matrix (Fin n) (Fin n) ℂ)} (hz : z ∈ Z _) :
    env (conjLieB u) z = z := by
  let B := I → Matrix (Fin n) (Fin n) ℂ
  let i := LieHom.inr ℂ ℂ B
  let p := (AlgHom.snd ℂ ℂ B).toLieHom
  let u' : (ℂ × B)ˣ := Units.mkOfMulEqOne (1, (u : B)) (1, (↑(u⁻¹) : B))
    (Prod.ext (one_mul 1) (Units.mul_inv u))
  have hpi : p.comp i = LieHom.id := by ext x; rfl
  have hz' : env i z ∈ Z (U (ℂ × B)) := by
    let e := prodEquiv (K := ℂ) (L := ℂ) (M := B)
    let z' := Langlands.Algebra.TensorProductCenter.centerEquiv
      (K := ℂ) (A := U ℂ) (B := U B)
      ((1 : Z (U ℂ)) ⊗ₜ[ℂ] (⟨z, hz⟩ : Z (U B)))
    have h := (center e.symm z').property
    change e.symm z'.val ∈ Z _ at h
    simpa only [e, z', Langlands.Algebra.TensorProductCenter.centerEquiv_tmul,
      Subalgebra.coe_one, prodEquiv_symm_tmul, map_one, one_mul, prodRight] using h
  have hFix : env (conjLieB u') (env i z) = env i z := envMap_conj_matrixProd u' hz'
  have hconj : (conjLieB u').comp i = i.comp (conjLieB u) := by
    apply LieHom.ext
    intro x
    simp only [LieHom.comp_apply, conjLieB_apply]
    apply Prod.ext
    · change (1 : ℂ) * 0 * 1 = 0
      simp
    · rfl
  have hEq : env (conjLieB u') (env i z) = env i (env (conjLieB u) z) := by
    change ((env (conjLieB u')).comp (env i)) z = ((env i).comp (env (conjLieB u))) z
    rw [map_comp, map_comp, hconj]
  have hi : Function.Injective (env i) := by
    have h : (env p).comp (env i) = AlgHom.id ℂ (U B) := by
      rw [map_comp, hpi]
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro x
      change env LieHom.id (ι x) = ι x
      rw [map_generator, LieHom.id_apply]
    intro x y heq
    have hx : env p (env i x) = x := DFunLike.congr_fun h x
    have hy : env p (env i y) = y := DFunLike.congr_fun h y
    exact hx.symm.trans ((congrArg (env p) heq).trans hy)
  exact hi (hEq.symm.trans hFix)

/-- All group adjoints act trivially on the center in the two complex matrix factors. -/
theorem complexGeneralLinearEnvelopingCenter : ComplexGeneralLinearEnvelopingCenterStatement := by
  intro n R hR eP heP g z hz
  let B := Bool → Matrix (Fin n) (Fin n) ℂ
  let m : MatrixAlgebra n →* B :=
    { toFun := fun X => (complexification X).matrices
      map_one' := funext fun b => by
        change (complexification (1 : MatrixAlgebra n)).matrices b = 1
        cases b <;> simp [complexification]
      map_mul' := fun X Y => funext fun b => by
        change (complexification (X * Y)).matrices b =
          (complexification X).matrices b * (complexification Y).matrices b
        cases b <;> simp [complexification, Matrix.map_mul] }
  let u : Bˣ := Units.map m g
  let eB : HarrisUnitaryLieAlgebra n Bool ≃ₗ⁅ℂ⁆ B :=
    { LinearEquiv.refl ℂ B with map_lie' := fun {_ _} => rfl }
  let e := eP.trans eB
  have hadj (x : R.complexLieAlgebra) : e (R.complexAdjoint g x) = conjLieB u (e x) := by
    induction x using TensorProduct.inductionOn with
    | tmul c X =>
      change eB (eP (R.complexAdjoint g (c ⊗ₜ[ℝ] X))) =
        conjLieB u (eB (eP (c ⊗ₜ[ℝ] X)))
      rw [R.complexAdjoint_tmul, heP, heP, R.coe_adjoint_apply, hR, map_smul, map_smul, map_smul]
      congr 1
      change m ((g : MatrixAlgebra n) * (X : MatrixAlgebra n) *
        (↑(g⁻¹) : MatrixAlgebra n)) = conjLieB u (m (X : MatrixAlgebra n))
      rw [map_mul, map_mul, conjLieB_apply]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  let eU := enveloping e
  have hU :
      eU.toAlgHom.comp (R.envelopingAdjoint g).toAlgHom =
        (env (conjLieB u)).comp eU.toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change eU (R.envelopingAdjoint g (ι x)) = env (conjLieB u) (eU (ι x))
    rw [R.envelopingAdjoint_ι, enveloping_generator, enveloping_generator, map_generator, hadj]
  have hz' : eU z ∈ Z (U B) := (center eU ⟨z, hz⟩).property
  apply eU.injective
  exact (DFunLike.congr_fun hU z).trans (matrixFactors_envelopingCenter_fixed u hz')

end Langlands.RealReductive
