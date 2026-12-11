import Langlands.Representation.RealReductive.ComplexCompactTangentComparisonStatement

noncomputable section

open Langlands.Archimedean Langlands.LinearLieGroup Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct Matrix.Norms.L2Operator

set_option autoImplicit false

namespace Langlands.RealReductive

/-- Continuity and derivatives can be computed on the underlying matrices. -/
theorem complexCompactTangentComparison : ComplexCompactTangentComparisonStatement := by
  intro n R hR eK heK
  let M := Matrix (Fin n) (Fin n) ℂ
  let U := Matrix.unitaryGroup (Fin n) ℂ
  have hval (u : U) : ((eK.symm u : R.maximalCompact) : ComplexGroup n).val =
      fun _ => (u : M) := by
    funext i
    cases i
    have h := heK (eK.symm u)
    rw [MulEquiv.apply_symm_apply] at h
    exact h.symm
  have hinv (u : U) : (((eK.symm u : R.maximalCompact) : ComplexGroup n)⁻¹).val =
      fun _ => (u⁻¹ : U).val := by
    rw [← Subgroup.coe_inv, ← map_inv, hval]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : Continuous (fun k : R.maximalCompact => matrixOf (k : ComplexGroup n)) :=
      (continuous_apply ()).comp (Units.continuous_val.comp continuous_subtype_val)
    exact (h.congr fun k => (heK k).symm).subtype_mk (fun k => (eK k).2)
  · have h : Continuous (fun u : U => (eK.symm u : ComplexGroup n)) := by
      rw [Units.continuous_iff]
      constructor
      · change Continuous (fun u : U => (eK.symm u : ComplexGroup n).val)
        simp only [hval]
        exact continuous_pi fun _ => continuous_subtype_val
      · change Continuous (fun u : U => ((eK.symm u : ComplexGroup n)⁻¹).val)
        simp only [hinv]
        exact continuous_pi fun _ => continuous_subtype_val.comp continuous_inv
    exact h.subtype_mk (fun u => (eK.symm u).2)
  · rintro γ x ⟨h0, X, rfl, hX⟩
    refine ⟨X, rfl, by rw [h0, map_one], fun i j => ?_⟩
    let l : MatrixAlgebra n →ₗ[ℝ] ℂ :=
      (Matrix.entryLinearMap ℝ ℂ i j).comp (LinearMap.proj ())
    have hd := l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hX
    change HasDerivAt (fun t => (R.toUnits (γ t : ComplexGroup n)).val () i j)
      ((X : MatrixAlgebra n) () i j) 0 at hd
    simpa only [heK, hR, matrixOf] using hd
  · intro Y hY
    let const : M →ₗ[ℝ] MatrixAlgebra n := LinearMap.pi fun _ => LinearMap.id
    let X : R.lieAlgebra := ⟨const Y, by
      let := moduleNormedRing (MatrixAlgebra n)
      let := moduleNormedAlgebra (MatrixAlgebra n)
      have := moduleNormedRing_completeSpace (MatrixAlgebra n)
      exact R.mem_lieAlgebra.mpr fun t =>
        ⟨expUnit (MatrixAlgebra n) (t • const Y), by rw [hR, coe_expUnit]⟩⟩
    refine ⟨X, rfl, ?_, X, rfl, ?_⟩
    · change eK.symm (skewExp ((0 : ℝ) • Y) (star_real_smul_of_skew hY 0)) = 1
      rw [skewExp_zero_smul hY, map_one]
    · have h := const.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_exp_smul_zero Y)
      change HasDerivAt (fun t => const (NormedSpace.exp (t • Y))) (const Y) 0 at h
      simp only [hR, hval, coe_skewExp]
      exact h

end Langlands.RealReductive
