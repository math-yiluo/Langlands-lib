import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexRefinement
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! # Refining split parameters by a change of basis in the dual Levi -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint.Parameter

open ClassicalTits ClassicalWeight MatrixWeight OppositeRoot
open scoped _root_.Matrix Classical

variable {n : ℕ} {κ : Kind} {C L : Levi κ n}
  {W : Type} [Group W] [TopologicalSpace W] {η : W →ₜ* ℂˣ}
  (ψ : Parameter C .split η) (φ : Parameter L .split η)

theorem diagonal_of_full (h : L.splitCenter = ⊤) (w : W) :
    (φ.toFun w).val.IsDiag := by
  intro i j hij
  by_contra hn
  exact hij (weight_injective (restrict_injective h (φ.levi w i j hn)))

private theorem block_det_diag (ht : Twist.split.Fits L) (h : L.splitCenter = ⊤)
    (w : W) (hu : (φ.toFun w).val.IsUpperTriangular) (i : Fin n) :
    (φ.blockMatrix i w).det = (φ.toFun w).val (low i) (low i) := by
  have hu' : ((1 : GL (Fin (size κ n)) ℂ)⁻¹ * φ.toFun w * 1).val.IsUpperTriangular := by
    simpa using hu
  change (classSub (fun a => restrict L (weight κ n a)) (restrict L (axis i))
    (φ.toFun w).val).det = _
  rw [det_blockClass φ w (group κ n).one_mem (AntiForm.blocks_one _) hu',
    sum_weight_block ht (by decide) i, block_full h, torusOf_axis]
  change ((1 : GL (Fin (size κ n)) ℂ)⁻¹ * φ.toFun w * 1).val (low i) (low i) = _
  simp

theorem block_det_of_full (ht : Twist.split.Fits L) (h : L.splitCenter = ⊤)
    (w : W) (i : Fin n) :
    (φ.blockMatrix i w).det = (φ.toFun w).val (low i) (low i) :=
  φ.block_det_diag ht h w (fun _ _ hij => φ.diagonal_of_full h w (ne_of_gt hij)) i

/-- The same coarse Levi conjugates the two parameters at every element. -/
def LeviConjugate : Prop :=
  ∃ g : GL (Fin (size κ n)) ℂ, g ∈ group κ n ∧
    Blocks (fun a => restrict C (weight κ n a)) false g.val ∧
    ∀ w, g⁻¹ * ψ.toFun w * g = φ.toFun w

theorem refinesDiagonal_of_conjugate (ht : Twist.split.Fits L) (h : L.splitCenter = ⊤)
    (hc : ψ.LeviConjugate φ) : ψ.RefinesDiagonal φ := by
  obtain ⟨g, hg, hb, he⟩ := hc
  intro w
  have hu : (g⁻¹ * ψ.toFun w * g).val.IsUpperTriangular := by
    rw [he]
    exact fun _ _ hij => φ.diagonal_of_full h w (ne_of_gt hij)
  refine ⟨diagUnit hu, ⟨g, hg, hb, hu, rfl⟩, fun i => ?_⟩
  rw [φ.block_det_of_full ht h]
  change (g⁻¹ * ψ.toFun w * g).val (low i) (low i) = _
  rw [he]

theorem bounded_of_conjugate (hψ : ψ.Bounded) (hc : ψ.LeviConjugate φ) : φ.Bounded := by
  obtain ⟨g, _, _, he⟩ := hc
  let f := fun a : GL (Fin (size κ n)) ℂ => g⁻¹ * a * g
  have hf : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  have hk := IsCompact.image hψ hf
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  rintro _ ⟨w, rfl⟩
  exact ⟨_, subset_closure (Set.mem_range_self w), he w⟩

/-- Simultaneous diagonalization within the dual Levi. -/
structure LeviDiagonalization where
  basis : GL (Fin (size κ n)) ℂ
  dual : basis ∈ group κ n
  levi : Blocks (fun a => restrict C (weight κ n a)) false basis.val
  diagonal : ∀ w, (basis⁻¹ * ψ.toFun w * basis).val.IsDiag

namespace LeviDiagonalization

variable {ψ} (T : ψ.LeviDiagonalization)

/-- A diagonal parameter already uses the standard basis. -/
def standard (hd : ∀ w, (ψ.toFun w).val.IsDiag) : ψ.LeviDiagonalization where
  basis := 1
  dual := (group κ n).one_mem
  levi := AntiForm.blocks_one _
  diagonal w := by simpa using hd w

private theorem mul (w z : W) : ψ.toFun (w * z) = ψ.toFun w * ψ.toFun z := by
  apply Units.ext
  rw [ψ.cocycle, Units.val_mul]
  simp [twistGroup]

/-- The same diagonal values define a split parameter for any finer Levi. -/
def fine (L : Levi κ n) : Parameter L .split η where
  toFun w := T.basis⁻¹ * ψ.toFun w * T.basis
  continuous := (continuous_const.mul ψ.continuous).mul continuous_const
  dual w := conj_mem_group T.dual (ψ.dual w)
  levi w := by
    intro i j hij
    have he : i = j := Classical.byContradiction fun h => hij (T.diagonal w h)
    simp [he]
  cocycle w z := by
    have he : T.basis⁻¹ * ψ.toFun (w * z) * T.basis =
        (T.basis⁻¹ * ψ.toFun w * T.basis) * (T.basis⁻¹ * ψ.toFun z * T.basis) := by
      rw [mul]
      group
    rw [he, Units.val_mul]
    simp [twistGroup]

theorem conjugate (L : Levi κ n) : ψ.LeviConjugate (T.fine L) :=
  ⟨T.basis, T.dual, T.levi, fun _ => rfl⟩

theorem bounded (L : Levi κ n) (hψ : ψ.Bounded) : (T.fine L).Bounded :=
  ψ.bounded_of_conjugate _ hψ (T.conjugate L)

theorem refinesDiagonal (ht : Twist.split.Fits L) (h : L.splitCenter = ⊤) :
    ψ.RefinesDiagonal (T.fine L) :=
  ψ.refinesDiagonal_of_conjugate _ ht h (T.conjugate L)

end LeviDiagonalization
end Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint.Parameter
