import Langlands.Representation.Archimedean.ComplexMinorMonomialCalculus

/-!
# Holomorphy of the minor monomial

The minor monomial `v(g) = det(g)^d ∏_j Δ_{j+1}(g)^{c_j}` is a holomorphic function of the
entries of `g` on the invertible matrices. Hence its right derivatives are complex linear in the
direction: `R(i X) v = i R(X) v`.
-/

noncomputable section

open Matrix Finset
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.LowestKType

open ComplexLowestKType ComplexMinorProduct

variable {n : ℕ}

theorem contDiff_entry_complex (p q : Fin n) :
    ContDiff ℂ ∞ (fun y : Matrix (Fin n) (Fin n) ℂ => y p q) := by
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun y => y p q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap L).contDiff

theorem contDiff_det_complex {m : ℕ} :
    ContDiff ℂ ∞ (fun y : Matrix (Fin m) (Fin m) ℂ => y.det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiff.sum fun σ _ => contDiff_const.mul
    (contDiff_prod fun i _ => contDiff_entry_complex (σ i) i)

theorem contDiff_submatrix_complex {m : ℕ} (r s : Fin m → Fin n) :
    ContDiff ℂ ∞ (fun y : Matrix (Fin n) (Fin n) ℂ => y.submatrix r s) := by
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun y => y.submatrix r s, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap L).contDiff

theorem contDiff_minor_complex (j : Fin n) : ContDiff ℂ ∞ (minor j) :=
  contDiff_det_complex.comp (contDiff_submatrix_complex _ _)

/-- The minor monomial is complex differentiable at every invertible matrix. -/
theorem differentiableAt_minorMonomial (c : Fin n → ℕ) (d : ℤ) {y : Matrix (Fin n) (Fin n) ℂ}
    (hy : IsUnit y) : DifferentiableAt ℂ (minorMonomial c d) y := by
  have hdet : DifferentiableAt ℂ (fun y : Matrix (Fin n) (Fin n) ℂ => y.det) y :=
    (contDiff_det_complex.differentiable (by simp)) y
  have hprod : DifferentiableAt ℂ (fun y : Matrix (Fin n) (Fin n) ℂ => ∏ j, minor j y ^ c j) y :=
    ((contDiff_prod fun j _ => (contDiff_minor_complex j).pow (c j)).differentiable
      (by simp)) y
  exact (hdet.zpow (Or.inl ((Matrix.isUnit_iff_isUnit_det y).1 hy).ne_zero)).mul hprod

/-- The extension of the minor monomial by zero agrees with the minor monomial near every
invertible matrix. -/
theorem unitsExtension_minorFun_eventuallyEq (c : Fin n → ℕ) (d : ℤ)
    (g : Langlands.GeneralLinear n ℂ) :
    unitsExtension (minorFun c d) =ᶠ[nhds (g : Matrix (Fin n) (Fin n) ℂ)] minorMonomial c d := by
  filter_upwards [isOpen_setOf_isUnit_matrix.mem_nhds (by simp : IsUnit
    (g : Matrix (Fin n) (Fin n) ℂ))] with y hy
  have hy' : IsUnit y := hy
  simp only [unitsExtension, hy', dite_true, minorFun, IsUnit.unit_spec]

theorem differentiableAt_unitsExtension_minorFun (c : Fin n → ℕ) (d : ℤ)
    (g : Langlands.GeneralLinear n ℂ) :
    DifferentiableAt ℂ (unitsExtension (minorFun c d)) (g : Matrix (Fin n) (Fin n) ℂ) :=
  (differentiableAt_minorMonomial c d (by simp)).congr_of_eventuallyEq
    (unitsExtension_minorFun_eventuallyEq c d g)

/-- **Complex linearity of right derivatives of the minor monomial.** -/
theorem rightDerivative_minorFun_I_smul (c : Fin n → ℕ) (d : ℤ) (X : Matrix (Fin n) (Fin n) ℂ)
    (g : Langlands.GeneralLinear n ℂ) :
    rightDerivative (matrixModel ℂ n) (Complex.I • X) (minorFun c d) g =
      Complex.I * rightDerivative (matrixModel ℂ n) X (minorFun c d) g := by
  rw [rightDerivative_eq_fderiv (contMDiff_minorFun c d),
    rightDerivative_eq_fderiv (contMDiff_minorFun c d),
    (differentiableAt_unitsExtension_minorFun c d g).fderiv_restrictScalars ℝ,
    Matrix.mul_smul]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]

end Langlands.Archimedean.LowestKType
