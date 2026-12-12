import Langlands.BaseChange.RegularCyclicBasis
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Matrix

/-! # Power coordinates of regular matrices -/

noncomputable section

set_option autoImplicit false

open Matrix Topology

namespace Langlands.BaseChange.Unitary

variable {K : Type*} [Field K] {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) K

/-- Evaluate coefficients in the first `n` powers of a matrix. -/
def evaluateMatrixPowers (c : Fin n → K) (A : Mat) : Mat :=
  ∑ j : Fin n, c j • A ^ (j : ℕ)

/-- Coordinates obtained by evaluating a commuting matrix on a cyclic vector. -/
def cyclicMatrixCoordinates (A : Mat) (v : Fin n → K) (B : Mat) : Fin n → K :=
  (cyclicBasisMatrix A v)⁻¹ *ᵥ (B *ᵥ v)

theorem evaluateMatrixPowers_cyclicMatrixCoordinates {A B : Mat} {v : Fin n → K}
    (hv : IsUnit (cyclicBasisMatrix A v)) (h : Commute B A) :
    evaluateMatrixPowers (cyclicMatrixCoordinates A v B) A = B := by
  have hm : Commute (evaluateMatrixPowers (cyclicMatrixCoordinates A v B) A) A :=
    Commute.sum_left _ _ _ fun j _ =>
      ((Commute.refl A).pow_left (j : ℕ)).smul_left _
  apply eq_of_commute_mulVec_eq hv hm h
  rw [evaluateMatrixPowers, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  simp_rw [← cyclicBasisMatrix_col A v]
  calc
    ∑ j : Fin n, cyclicMatrixCoordinates A v B j • (cyclicBasisMatrix A v).col j =
        cyclicBasisMatrix A v *ᵥ cyclicMatrixCoordinates A v B := by
      ext i
      simp only [Matrix.mulVec_apply_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.col_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = B *ᵥ v := by
      rw [cyclicMatrixCoordinates, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hv), Matrix.one_mulVec]

theorem semiconjBy_evaluateMatrixPowers {U A A' : Mat} (h : SemiconjBy U A A')
    (c : Fin n → K) : SemiconjBy U (evaluateMatrixPowers c A) (evaluateMatrixPowers c A') := by
  rw [SemiconjBy, evaluateMatrixPowers, evaluateMatrixPowers, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => ((h.pow_right (j : ℕ)).smul_right (c j)).eq

section Topology

variable [TopologicalSpace K] [IsTopologicalRing K] {X : Type*} [TopologicalSpace X]

theorem continuous_evaluateMatrixPowers {c : X → Fin n → K} {A : X → Mat}
    (hc : Continuous c) (hA : Continuous A) :
    Continuous (fun x => evaluateMatrixPowers (c x) (A x)) :=
  continuous_finsetSum _ fun j _ => ((continuous_apply j).comp hc).smul (hA.pow _)

theorem continuous_cyclicMatrixCoordinates [ContinuousInv₀ K] {A B : X → Mat} (v : Fin n → K)
    (hA : Continuous A) (hB : Continuous B) (h : ∀ x, IsUnit (cyclicBasisMatrix (A x) v)) :
    Continuous (fun x => cyclicMatrixCoordinates (A x) v (B x)) := by
  have hc : Continuous (fun x => cyclicBasisMatrix (A x) v) :=
    continuous_matrix fun i j =>
      (continuous_apply i).comp ((hA.pow (j : ℕ)).matrix_mulVec continuous_const)
  have hi : Continuous (fun x => (cyclicBasisMatrix (A x) v)⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro x
    apply (continuousAt_matrix_inv _ ?_).comp hc.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (h x)))
  exact hi.matrix_mulVec (hB.matrix_mulVec continuous_const)

end Topology

end Langlands.BaseChange.Unitary
