import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup
import Langlands.Group.AlgebraicMatrixPowers
import Langlands.Group.ComplexUnitZariskiClosure
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # Complex scalar multiplication in a polynomial matrix group's Lie algebra -/

open Matrix NormedSpace Langlands.LinearLieGroup
open Langlands.Group.AlgebraicMatrixPowers Langlands.GroupScheme.GeneralLinear
open scoped Matrix.Norms.Operator

namespace Langlands.Endoscopy.Data

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private lemma analytic_exp_coordinate (X : Mat) (k : Coordinate (Fin n)) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => values (expUnit Mat (w • X)) k) z := by
  have h : AnalyticAt ℂ (fun w : ℂ => w • X) z := analyticAt_id.smul analyticAt_const
  have hentry {f : ℂ → Mat} (hf : AnalyticAt ℂ f z) (i j : Fin n) :
      AnalyticAt ℂ (fun w => exp (f w) i j) z := by
    let L : Mat →ₗ[ℂ] ℂ :=
      { toFun := fun A => A i j
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact (L.toContinuousLinearMap.analyticAt _).comp ((exp_analytic (𝕂 := ℂ) (f z)).comp hf)
  cases k with
  | entry i j => exact hentry h i j
  | inverseEntry i j => exact hentry h.neg i j

/-- The real one-parameter subgroup associated to a Lie algebra element of a closed,
complex polynomially defined matrix group extends inside the group to all complex parameters. -/
theorem expUnit_complex_smul_mem (H : Subgroup (GL (Fin n) ℂ)) (hpoly : IsPolynomiallyDefined H)
    (hH : IsClosed (H : Set (GL (Fin n) ℂ))) (X : Mat) (hX : X ∈ lieSubmodule H hH) (z : ℂ) :
    expUnit Mat (z • X) ∈ H := by
  obtain ⟨S, hS⟩ := hpoly
  apply (hS _).mpr
  intro p hp
  let F : ℂ → Coordinate (Fin n) → ℂ := fun w => values (expUnit Mat (w • X))
  have ha : AnalyticOnNhd ℂ (fun w => MvPolynomial.eval (F w) p) Set.univ := by
    intro w _
    exact AnalyticAt.aeval_mvPolynomial (f := F) (fun k => analytic_exp_coordinate X k w) p
  apply Langlands.ComplexUnitZariskiClosure.entire_eq_zero_of_eventually_real ha _ z
  refine Filter.Eventually.of_forall fun t => ?_
  change MvPolynomial.eval (values (expUnit Mat ((t : ℂ) • X))) p = 0
  rw [Complex.coe_smul]
  exact (hS _).mp (show expUnit Mat (t • X) ∈ H from (mem_lieSubmodule hH).mp hX t) p hp

/-- Closure under multiplication by `i` of the real Lie algebra of a closed matrix
subgroup cut out by complex polynomial equations in entries and inverse entries. -/
theorem smul_I_mem_lieSubmodule (H : Subgroup (GL (Fin n) ℂ)) (hpoly : IsPolynomiallyDefined H)
    (hH : IsClosed (H : Set (GL (Fin n) ℂ))) (X : Mat) (hX : X ∈ lieSubmodule H hH) :
    Complex.I • X ∈ lieSubmodule H hH := by
  change ∀ t : ℝ, expUnit Mat (t • Complex.I • X) ∈ H
  intro t
  rw [← smul_assoc]
  exact expUnit_complex_smul_mem H hpoly hH X hX _

end Langlands.Endoscopy.Data
