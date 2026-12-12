import Langlands.Analysis.BilinFormExponentialLaplacian
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section

open Module

namespace Langlands.Analysis

section Field

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate)

/-- Evaluate a covector on its vector under the inverse bilinear form. -/
def bilinFormInverseCovectorQuadratic (f : Dual K E) : K :=
  f ((B.toDual hB).symm f)

theorem bilinFormInverseCovectorQuadratic_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K E) (f : Dual K E) :
    bilinFormInverseCovectorQuadratic B hB f = ∑ i, f (B.dualBasis hB b i) * f (b i) := by
  let z := (B.toDual hB).symm f
  have hz : z = ∑ i, f (b i) • B.dualBasis hB b i := by
    calc
      z = ∑ i, (B.dualBasis hB b).repr z i • B.dualBasis hB b i :=
        ((B.dualBasis hB b).sum_repr z).symm
      _ = _ := by
        simp only [LinearMap.BilinForm.dualBasis_repr_apply, z,
          LinearMap.BilinForm.apply_toDual_symm_apply]
  change f z = _
  rw [hz, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

/-- A bilinear isometry induces an isometry of the inverse form on covectors. -/
theorem bilinFormInverseCovectorQuadratic_comp_isometry (e : B.IsometryEquiv B) (f : Dual K E) :
    bilinFormInverseCovectorQuadratic B hB (f.comp e.toLinearEquiv.toLinearMap) =
      bilinFormInverseCovectorQuadratic B hB f := by
  let z := (B.toDual hB).symm f
  have hz : (B.toDual hB).symm (f.comp e.toLinearEquiv.toLinearMap) = e.symm z := by
    apply (B.toDual hB).injective
    rw [LinearEquiv.apply_symm_apply]
    ext x
    change f (e x) = B (e.symm z) x
    calc
      f (e x) = B z (e x) := (LinearMap.BilinForm.apply_toDual_symm_apply f (e x)).symm
      _ = B (e.symm z) x := by
        have he := e.map_app x (e.symm z)
        change B (e (e.toLinearEquiv.symm z)) (e x) = B (e.symm z) x at he
        rw [show e (e.toLinearEquiv.symm z) = z from e.toLinearEquiv.apply_symm_apply z] at he
        exact he
  simp only [bilinFormInverseCovectorQuadratic, hz, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact congrArg f (e.toLinearEquiv.apply_symm_apply z)

end Field

section RealRestriction

variable {V E ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι]

/-- The quadratic value on the restriction of a complex covector is its
    complex inverse-form value in compatible real and complex bases. -/
theorem complexCovectorQuadratic_restrictScalars
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (b : Basis ι ℝ V)
    (C : LinearMap.BilinForm ℂ E) (hC : C.Nondegenerate) (c : Basis ι ℂ E)
    (J : V →ₗ[ℝ] E) (hJ : ∀ i, J (b i) = c i)
    (hBC : ∀ v w, C (J v) (J w) = (B v w : ℂ)) (f : Dual ℂ E) :
    complexCovectorQuadratic B hB b (((f.restrictScalars ℝ).comp J).toContinuousLinearMap) =
      bilinFormInverseCovectorQuadratic C hC f := by
  have hdual : C.dualBasis hC c = (fun i ↦ J (B.dualBasis hB b i)) := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro i j
    rw [← hJ j, hBC, LinearMap.BilinForm.apply_dualBasis_left]
    split <;> simp
  rw [bilinFormInverseCovectorQuadratic_eq_sum C hC c]
  change ∑ i, f (J (B.dualBasis hB b i)) * f (J (b i)) = _
  simp only [← hJ, hdual]

end RealRestriction

end Langlands.Analysis
