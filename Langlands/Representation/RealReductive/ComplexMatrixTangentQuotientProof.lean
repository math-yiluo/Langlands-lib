import Langlands.Representation.RealReductive.ComplexMatrixTangentQuotientStatement
import Langlands.Shimura.Unitary.ComplexMatrixSplitting
import Langlands.Shimura.Unitary.DefinitePositivity

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct Matrix

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

/-- The coordinate sum on the two complex Lie factors has the complexified
skew-Hermitian subspace as kernel. -/
theorem complexMatrixTangentQuotient : ComplexMatrixTangentQuotientStatement := by
  intro n R hR hdag eL heL
  let M := Matrix (Fin n) (Fin n) ℂ
  let u : R.complexLieAlgebra ≃ₗ[ℂ] M × M :=
    eL.trans (ComplexMatrix.complexEquiv n).toLinearEquiv
  let transpose : M →ₗ[ℂ] M := (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ).toLinearMap
  let f : R.complexLieAlgebra →ₗ[ℂ] M :=
    (LinearMap.fst ℂ M M + transpose.comp (LinearMap.snd ℂ M M)).comp u.toLinearMap
  let C := R.lieCartan.baseChange ℂ
  have hdag' (X : MatrixAlgebra n) : R.dagger X () = (X ()).conjTranspose := by
    rw [hdag]
    exact signatureAdjoint_self_apply n _
  have htmul (z : ℂ) (X : R.lieAlgebra) : u (z ⊗ₜ[ℝ] X) =
      (z • (X : MatrixAlgebra n) (), z • ((X : MatrixAlgebra n) ()).map star) := by
    have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    suffices h : u ((1 : ℂ) ⊗ₜ[ℝ] X) =
        ((X : MatrixAlgebra n) (), ((X : MatrixAlgebra n) ()).map star) by
      rw [hz, map_smul, h]
      rfl
    change ComplexMatrix.complexEquiv n (eL ((1 : ℂ) ⊗ₜ[ℝ] X)) = _
    rw [heL, ComplexMatrix.complexEquiv_tmul, one_smul, one_smul]
  have hf (x : R.complexLieAlgebra) : f x = (u x).1 + (u x).2.transpose := rfl
  have hf_tmul (z : ℂ) (X : R.lieAlgebra) :
      f (z ⊗ₜ[ℝ] X) = z • ((X : MatrixAlgebra n) () + ((X : MatrixAlgebra n) ()).conjTranspose) := by
    rw [hf, htmul]
    exact (smul_add _ _ _).symm
  have huC (x : R.complexLieAlgebra) : u (C x) = (-(u x).2ᵀ, -(u x).1ᵀ) := by
    induction x using TensorProduct.inductionOn with
    | tmul z X =>
      have hCX : ((R.lieCartan X : R.lieAlgebra) : MatrixAlgebra n) () =
          -((X : MatrixAlgebra n) ()).conjTranspose := by
        rw [R.coe_lieCartan, Pi.neg_apply, hdag']
      change u (z ⊗ₜ[ℝ] R.lieCartan X) = _
      rw [htmul, htmul, hCX]
      apply Prod.ext <;> ext i j <;> simp [Matrix.conjTranspose_apply]
    | add x y hx hy =>
      have h (A B : Matrix (Fin n) (Fin n) ℂ) : -Aᵀ + -Bᵀ = -(A + B)ᵀ := by
        rw [Matrix.transpose_add, neg_add]
      apply Prod.ext <;>
        simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add] <;> exact h _ _
  have hfC (x : R.complexLieAlgebra) : f (C x) = -f x := by
    simp only [hf, huC, Matrix.transpose_neg, Matrix.transpose_transpose]
    rw [neg_add, add_comm]
  have haddC (x : R.complexLieAlgebra) : x + C x ∈ R.kAlgebra.toSubmodule := by
    induction x using TensorProduct.inductionOn with
    | tmul z X =>
      change (z ⊗ₜ[ℝ] X) + (z ⊗ₜ[ℝ] R.lieCartan X) ∈ _
      rw [← TensorProduct.tmul_add, R.kAlgebra_toSubmodule]
      apply Submodule.tmul_mem_baseChange_of_mem
      apply R.mem_realKAlgebra_iff_lieCartan.mpr
      have h : R.lieCartan (R.lieCartan X) = X := by
        apply Subtype.ext
        change -R.dagger.linear (-R.dagger.linear (X : MatrixAlgebra n)) = (X : MatrixAlgebra n)
        rw [map_neg, neg_neg]
        exact R.dagger.apply_apply _
      rw [map_add, h, add_comm]
    | add x y hx hy =>
      rw [map_add, add_add_add_comm]
      exact Submodule.add_mem _ hx hy
  have hker : LinearMap.ker f = R.kAlgebra.toSubmodule := by
    apply le_antisymm
    · intro x hx
      have h₁ : (u x).1 = -(u x).2ᵀ := eq_neg_of_add_eq_zero_left ((hf x).symm.trans hx)
      have h₂ : (u x).2 = -(u x).1ᵀ := by
        have h := congrArg Matrix.transpose h₁
        rw [Matrix.transpose_neg, Matrix.transpose_transpose] at h
        rw [h, neg_neg]
      have he : C x = x := u.injective ((huC x).trans (Prod.ext h₁.symm h₂.symm))
      have h := Submodule.smul_mem R.kAlgebra.toSubmodule (2 : ℂ)⁻¹ (haddC x)
      rwa [he, ← two_smul ℂ x, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h
    · rw [R.kAlgebra_toSubmodule_eq_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨X, hX, rfl⟩
      have hX' : ((X : MatrixAlgebra n) ()).conjTranspose = -(X : MatrixAlgebra n) () := by
        rw [← hdag', R.mem_realKAlgebra.mp hX]
        rfl
      change f ((1 : ℂ) ⊗ₜ[ℝ] X) = 0
      rw [hf_tmul, hX', add_neg_cancel, smul_zero]
  have hsurj : Function.Surjective f := by
    intro A
    refine ⟨u.symm (A, 0), ?_⟩
    rw [hf, u.apply_symm_apply]
    simp
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)
  have he (x : R.complexLieAlgebra) : e (R.kAlgebra.toSubmodule.mkQ x) = f x := by
    exact f.quotKerEquivOfSurjective_apply_mk hsurj x
  refine ⟨e, fun X => by rw [he, hf_tmul, one_smul], ?_, fun x => by rw [he, he, hfC]⟩
  intro k x
  obtain ⟨x, rfl⟩ := R.kAlgebra.toSubmodule.mkQ_surjective x
  change e (R.harishChandraPair.tangentAction k
    (R.harishChandraPair.kAlgebra.toSubmodule.mkQ x)) = _
  rw [R.harishChandraPair.tangentAction_apply_mkQ]
  change e (R.kAlgebra.toSubmodule.mkQ (R.pairAdjoint k x)) = _
  rw [he, he]
  let a := matrixOf (k : ComplexGroup n)
  let b := matrixOf (k : ComplexGroup n)⁻¹
  have hab : a * b = 1 := congrFun (k.val.mul_inv) ()
  have ha : star a * a = 1 := by
    have h := congrFun ((R.mem_maximalCompact_iff_dagger_mul_self (k : ComplexGroup n)).mp k.2) ()
    rw [hR] at h
    change R.dagger ((k : ComplexGroup n) : MatrixAlgebra n) () * a = 1 at h
    rwa [hdag'] at h
  have ha' : star a = b := by
    rw [← mul_one (star a), ← hab, ← mul_assoc, ha, one_mul]
  have hb' : star b = a := by rw [← ha', star_star]
  let adj : M →ₗ[ℂ] M :=
    { toFun := fun Y => a * Y * b
      map_add' := fun Y Z => by rw [mul_add, add_mul]
      map_smul' := fun z Y => by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  change f (R.pairAdjoint k x) = adj (f x)
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    rw [R.pairAdjoint_tmul, hf_tmul, hf_tmul, map_smul]
    have hX : ((R.maximalCompactAdjoint k X : R.lieAlgebra) : MatrixAlgebra n) () =
        a * (X : MatrixAlgebra n) () * b := by
      rw [R.coe_maximalCompactAdjoint, hR]
      rfl
    rw [hX]
    change z • (_ + star (a * (X : MatrixAlgebra n) () * b)) =
      z • (a * ((X : MatrixAlgebra n) () + star ((X : MatrixAlgebra n) ())) * b)
    rw [star_mul, star_mul, ha', hb', mul_add, add_mul]
    simp only [mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

end Langlands.RealReductive
