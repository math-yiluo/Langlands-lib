import Langlands.Algebra.RankOneMatrixParabolic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module

/-! # The weight-zero projection of a rank-one matrix grading -/

noncomputable section

open Matrix

set_option autoImplicit false

namespace Langlands.Algebra.RankOneMatrix

section Polynomial

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The polynomial projector onto weight zero for an action with weights in
`{-2, -1, 0, 1, 2}`. -/
def zeroWeightProjector (T : Module.End ℝ V) : Module.End ℝ V :=
  (1 / 4 : ℝ) • ((T.comp T - LinearMap.id).comp (T.comp T - (4 : ℝ) • LinearMap.id))

theorem zeroWeightProjector_coordinate (T : Module.End ℝ V) (f : V →ₗ[ℝ] W)
    {k : ℤ} (hlo : -2 ≤ k) (hhi : k ≤ 2) (h : ∀ x, f (T x) = (k : ℝ) • f x) (x : V) :
    f (zeroWeightProjector T x) = if k = 0 then f x else 0 := by
  have he : (1 / 4 : ℝ) * ((k : ℝ) ^ 2 - 1) * ((k : ℝ) ^ 2 - 4) =
      if k = 0 then 1 else 0 := by
    interval_cases k <;> norm_num
  calc
    _ = ((1 / 4 : ℝ) * ((k : ℝ) ^ 2 - 1) * ((k : ℝ) ^ 2 - 4)) • f x := by
      simp only [zeroWeightProjector, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub, h]
      module
    _ = _ := by rw [he]; split <;> simp

theorem zeroWeightProjector_commute (T S : Module.End ℝ V)
    (h : ∀ x, S (T x) = T (S x)) (x : V) :
    S (zeroWeightProjector T x) = zeroWeightProjector T (S x) := by
  simp only [zeroWeightProjector, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub, h]

end Polynomial

section Matrix

variable {ι : Type*} [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

/-- Keep the entries between coordinates of equal split weight. -/
def leviMatrixProjection (a b : ι) (U : Mat) : Mat :=
  fun i j => if weight a b i = weight a b j then U i j else 0

theorem leviMatrixProjection_apply (a b : ι) (U : Mat) (i j : ι) :
    leviMatrixProjection a b U i j = if weight a b i = weight a b j then U i j else 0 := rfl

theorem leviMatrixProjection_one (a b : ι) : leviMatrixProjection a b (1 : Mat) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [leviMatrixProjection_apply]
  · simp [leviMatrixProjection_apply, Matrix.one_apply_ne hij]

variable [Fintype ι]

/-- Multiplication of weight-zero parts agrees with the weight-zero part of the
product for matrices that have zero entries of negative weight. -/
def RankOneMatrixLeviProjectionStatement (a b : ι) : Prop :=
  ∀ U V : Mat, U.BlockTriangular (fun i => -weight a b i) →
    V.BlockTriangular (fun i => -weight a b i) →
    leviMatrixProjection a b (U * V) = leviMatrixProjection a b U * leviMatrixProjection a b V

theorem rankOneMatrixLeviProjectionStatement (a b : ι) :
    RankOneMatrixLeviProjectionStatement a b := by
  intro U V hU hV
  ext i j
  by_cases hij : weight a b i = weight a b j
  · rw [leviMatrixProjection_apply, ite_eq_left hij, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hik : weight a b i = weight a b k
    · simp only [leviMatrixProjection_apply, hik, hik.symm.trans hij, ite_true]
    · have hu : leviMatrixProjection a b U i k = 0 := ite_eq_right hik
      rw [hu, zero_mul]
      rcases lt_or_gt_of_ne hik with h | h
      · rw [hU (by omega : -weight a b k < -weight a b i), zero_mul]
      · rw [hV (by omega : -weight a b j < -weight a b k), mul_zero]
  · rw [leviMatrixProjection_apply, ite_eq_right hij, Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : weight a b i = weight a b k
    · have hkj : weight a b k ≠ weight a b j := fun h => hij (hik.trans h)
      simp only [leviMatrixProjection_apply, hik, hkj, ite_true, ite_false, mul_zero]
    · simp only [leviMatrixProjection_apply, hik, ite_false, zero_mul]

end Matrix

end Langlands.Algebra.RankOneMatrix
