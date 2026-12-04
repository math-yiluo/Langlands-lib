import Langlands.Shimura.Coefficients.AlgebraicCurveCoefficients
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Descent of homogeneous equations on a scalar-extended coefficient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraicCurve

open AlgebraInvolution
open scoped TensorProduct

variable {k S T W : Type} [Field k] [Field S] [Field T]
  [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T] [AddCommGroup W] [Module k W]

/-- The constant vector in a field extension is a semilinear injection. -/
theorem constantVector_injective : Function.Injective
    (constantVector (k := k) (S := S) (T := T) (W := W)) := by
  let f := (IsScalarTower.toAlgHom k S T).toLinearMap
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (IsScalarTower.toAlgHom k S T).injective)
  have he (v : S ⊗[k] W) : g.rTensor W (f.rTensor W v) = v := by
    rw [← LinearMap.rTensor_comp_apply, hg, LinearMap.rTensor_id_apply]
  exact Function.LeftInverse.injective he

/-- In a tensor tower, `t ⊗ v` corresponds to `t` times the constant vector associated to `v`. -/
theorem cancelBaseChange_tmul_constantVector (t : T) (v : S ⊗[k] W) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange k S T T W (t ⊗ₜ[S] v) =
      t • (constantVector v : T ⊗[k] W) := by
  induction v using TensorProduct.inductionOn with
  | tmul s w =>
    simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, constantVector,
      LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.smul_tmul', smul_eq_mul]
    change (s • t) ⊗ₜ[k] w = (t * algebraMap S T s) ⊗ₜ[k] w
    rw [Algebra.smul_def, mul_comm]
  | add v w hv hw => simp only [TensorProduct.tmul_add, map_add, smul_add, hv, hw]

/-- A nonzero vector satisfying homogeneous equations in a further field extension
has a nonzero coefficient over the smaller field satisfying the same equations. -/
theorem exists_nonzero_of_constantVector_equations {ι : Type*}
    (D : ι → Module.End S (S ⊗[k] W)) (D' : ι → Module.End T (T ⊗[k] W))
    (hD : ∀ i w, D' i (constantVector w) = constantVector (D i w))
    (v : T ⊗[k] W) (hv : v ≠ 0) (hV : ∀ i, D' i v = 0) :
    ∃ w : S ⊗[k] W, w ≠ 0 ∧ ∀ i, D i w = 0 := by
  classical
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange k S T T W
  let t := e.symm v
  have ht : t ≠ 0 := by simpa only [t, ne_eq, e.symm.map_eq_zero_iff] using hv
  let b := Module.Free.chooseBasis S T
  let C := TensorProduct.equivFinsuppOfBasisLeft (N := S ⊗[k] W) b
  have hc : C t ≠ 0 := fun h => ht (C.injective (h.trans (map_zero C).symm))
  obtain ⟨j, hj⟩ : ∃ j, C t j ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (Finsupp.ext fun j => (h j).trans Finsupp.zero_apply.symm)
  refine ⟨C t j, hj, fun i => ?_⟩
  have heq : e.toLinearMap.comp ((D i).baseChange T) = (D' i).comp e.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z w
    change e ((D i).baseChange T (z ⊗ₜ[S] w)) = D' i (e (z ⊗ₜ[S] w))
    rw [LinearMap.baseChange_tmul, cancelBaseChange_tmul_constantVector,
      cancelBaseChange_tmul_constantVector, map_smul, hD]
  have hdt : (D i).baseChange T t = 0 := by
    apply e.injective
    have H := LinearMap.congr_fun heq t
    change e ((D i).baseChange T t) = D' i (e t) at H
    rw [show e t = v from e.apply_symm_apply v, hV] at H
    exact H.trans (map_zero e).symm
  let Li : T ⊗[S] (S ⊗[k] W) →ₗ[S] (S ⊗[k] W) :=
    (Finsupp.lapply j).comp C.toLinearMap
  have hcoef : Li.comp (((D i).baseChange T).restrictScalars S) = (D i).comp Li := by
    apply TensorProduct.ext'
    intro z w
    change C ((D i).baseChange T (z ⊗ₜ[S] w)) j = D i (C (z ⊗ₜ[S] w) j)
    simp only [LinearMap.baseChange_tmul, C, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
      map_smul]
  have H := LinearMap.congr_fun hcoef t
  change Li ((D i).baseChange T t) = D i (C t j) at H
  rw [hdt, map_zero] at H
  exact H.symm

end Langlands.Shimura.AlgebraicCurve
