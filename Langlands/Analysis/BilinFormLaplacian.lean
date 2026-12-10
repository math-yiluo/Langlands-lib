import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # The constant-coefficient Laplacian of a nondegenerate bilinear form -/

noncomputable section

open Module

set_option autoImplicit false

namespace Langlands.Analysis

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Pairing a left dual basis vector with any vector recovers its basis coordinate. -/
theorem bilinForm_dualBasis_apply_eq_repr {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : LinearMap.BilinForm ℝ W) (hB : B.Nondegenerate) (b : Basis ι ℝ W) (i : ι) (w : W) :
    B (B.dualBasis hB b i) w = b.repr w i := by
  have := b.finiteDimensional_of_finite
  rw [LinearMap.BilinForm.dualBasis, Basis.map_apply,
    LinearMap.BilinForm.apply_toDual_symm_apply, Basis.coe_dualBasis, Basis.coord_apply]

/-- Contract the Hessian with the inverse of `B`, using a basis and its `B`-dual. -/
def bilinFormLaplacian (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (b : Basis ι ℝ V) (F : V → E) (x : V) : E :=
  ∑ i, iteratedFDeriv ℝ 2 F x (Fin.snoc (fun _ : Fin 1 ↦ B.dualBasis hB b i) (b i))

theorem bilinFormLaplacian_basis_independent
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (b : Basis ι ℝ V) (c : Basis κ ℝ V) (F : V → E) (x : V) :
    bilinFormLaplacian B hB b F x = bilinFormLaplacian B hB c F x := by
  let H := iteratedFDeriv ℝ 2 F x
  let J := (continuousMultilinearCurryFin1 ℝ V E).toContinuousLinearEquiv.toContinuousLinearMap.comp
    H.curryLeft
  have hJ (v w : V) :
      J w v = H.curryRight (fun _ : Fin 1 ↦ w) v := by
    change continuousMultilinearCurryFin1 ℝ V E (H.curryLeft w) v = _
    simp only [continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply,
      ContinuousMultilinearMap.curryRight_apply]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [Fin.snoc_last]
      change Fin.cons (α := fun _ ↦ V) w (Fin.snoc 0 v) (Fin.succ (Fin.last 0)) = v
      rw [Fin.cons_succ, Fin.snoc_last]
    · rw [Subsingleton.elim k 0]
      change Fin.cons (α := fun _ ↦ V) w (Fin.snoc 0 v) 0 =
        Fin.snoc (α := fun _ ↦ V) (fun _ : Fin 1 ↦ w) v 0
      rw [Fin.cons_zero, Fin.snoc_apply_zero]
  change (∑ i, H.curryRight (fun _ : Fin 1 ↦ B.dualBasis hB b i) (b i)) =
    ∑ j, H.curryRight (fun _ : Fin 1 ↦ B.dualBasis hB c j) (c j)
  calc
    _ = ∑ i, ∑ j, c.repr (b i) j •
        H.curryRight (fun _ : Fin 1 ↦ B.dualBasis hB b i) (c j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => arg 2; rw [← c.sum_repr (b i)]
      simp only [map_sum, map_smul]
    _ = ∑ j, J (∑ i, c.repr (b i) j • B.dualBasis hB b i) (c j) := by
      rw [Finset.sum_comm]
      simp only [map_sum, map_smul, sum_apply, smul_apply, hJ]
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcoord (i : ι) : (B.dualBasis hB b).repr (B.dualBasis hB c j) i =
          c.repr (b i) j := by
        rw [LinearMap.BilinForm.dualBasis_repr_apply, bilinForm_dualBasis_apply_eq_repr]
      have hsum : (∑ i, c.repr (b i) j • B.dualBasis hB b i) = B.dualBasis hB c j := by
        simpa only [hcoord] using (B.dualBasis hB b).sum_repr (B.dualBasis hB c j)
      rw [hsum]
      exact hJ (c j) (B.dualBasis hB c j)

end Langlands.Analysis
