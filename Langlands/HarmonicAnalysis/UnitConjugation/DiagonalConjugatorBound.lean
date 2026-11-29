import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Height
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-! # Bounded conjugators from the coordinate projections of a split Cartan -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open HarishChandraSchwartz Matrix

universe u v

variable {F : Type u} [NormedField F]
  {ι : Type v} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "M" => Matrix ι ι F
local notation "G" => Mˣ

private theorem exists_column_pivot (g : G) (i : ι) :
    ∃ p : ι, (g : M) p i ≠ 0 ∧ ∀ k, ‖(g : M) k i‖ ≤ ‖(g : M) p i‖ := by
  classical
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => ‖(g : M) k i‖)
  have hmax (k : ι) : ‖(g : M) k i‖ ≤ ‖(g : M) p i‖ :=
    hp ▸ Finset.le_sup' (fun k => ‖(g : M) k i‖) (Finset.mem_univ k)
  refine ⟨p, ?_, hmax⟩
  intro hzero
  have hz (k : ι) : (g : M) k i = 0 := by
    apply norm_le_zero_iff.mp
    simpa only [hzero, norm_zero] using hmax k
  have h := congrArg (fun C : M => C i i) g.inv_val
  change (((g⁻¹ : G) : M) * (g : M)) i i = (1 : M) i i at h
  simp [Matrix.mul_apply, hz] at h

omit [Nonempty ι] in
private theorem conjugate_coordinate_projection_apply (g : G) (i k j : ι) :
    ((g : M) * diagonal (Pi.single i (1 : F)) * ((g⁻¹ : G) : M)) k j =
      (g : M) k i * ((g⁻¹ : G) : M) i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [Matrix.mul_diagonal]
  · intro l _ hli
    simp [Matrix.mul_diagonal, Pi.single_eq_of_ne hli]
  · simp

/-- After rescaling the columns of a conjugating matrix, its entries have norm at most one.
If the rank-one coordinate projections in the new frame have entry norm at most `R`, then
there is a conjugator with both its entry norm and its inverse entry norm at most `R`. -/
def DiagonalConjugatorBoundStatement (F : Type u) [NormedField F]
    (ι : Type v) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Prop :=
  ∀ (g : (Matrix ι ι F)ˣ) (a : ι → F) (R : ℝ), 1 ≤ R →
    (∀ i, entryNorm ((g : Matrix ι ι F) * diagonal (Pi.single i (1 : F)) *
      ((g⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F)) ≤ R) →
    ∃ h : (Matrix ι ι F)ˣ,
      (h : Matrix ι ι F) * diagonal a * ((h⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F) =
        (g : Matrix ι ι F) * diagonal a * ((g⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F) ∧
      entryNorm (h : Matrix ι ι F) ≤ 1 ∧ glNorm h ≤ R

theorem diagonalConjugatorBound : DiagonalConjugatorBoundStatement F ι := by
  classical
  intro g a R hR hProj
  choose pivot hp hmax using fun i => exists_column_pivot g i
  let δ (i : ι) := (g : M) (pivot i) i
  let d : G := {
    val := diagonal fun i => (δ i)⁻¹
    inv := diagonal δ
    val_inv := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      exact inv_mul_cancel₀ (hp i)
    inv_val := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      exact mul_inv_cancel₀ (hp i) }
  let h := g * d
  have hd : (d : M) = diagonal fun i => (δ i)⁻¹ := rfl
  have hdInv : ((d⁻¹ : G) : M) = diagonal δ := rfl
  have hval : (h : M) = (g : M) * diagonal (fun i => (δ i)⁻¹) := rfl
  have hinv : ((h⁻¹ : G) : M) = diagonal δ * ((g⁻¹ : G) : M) := by
    rw [show h = g * d from rfl, _root_.mul_inv_rev, Units.val_mul, hdInv]
  have hconj : (h : M) * diagonal a * ((h⁻¹ : G) : M) =
      (g : M) * diagonal a * ((g⁻¹ : G) : M) := by
    have hcomm : (d : M) * diagonal a = diagonal a * (d : M) := by
      rw [hd]
      exact (Matrix.commute_diagonal _ _).eq
    calc
      _ = (g : M) * ((d : M) * diagonal a * ((d⁻¹ : G) : M)) * ((g⁻¹ : G) : M) := by
        simp only [hval, hinv, hd, hdInv, mul_assoc]
      _ = _ := by rw [hcomm, mul_assoc (diagonal a), Units.mul_inv, mul_one]
  have hsmall (i j : ι) : ‖(h : M) i j‖ ≤ 1 := by
    rw [hval, Matrix.mul_diagonal, norm_mul, norm_inv, ← div_eq_mul_inv]
    exact (div_le_one (norm_pos_iff.mpr (hp j))).mpr (hmax j i)
  refine ⟨h, hconj, entryNorm_le hsmall, glNorm_le (fun i j => (hsmall i j).trans hR) ?_⟩
  intro i j
  rw [hinv, Matrix.diagonal_mul]
  change ‖(g : M) (pivot i) i * ((g⁻¹ : G) : M) i j‖ ≤ R
  rw [← conjugate_coordinate_projection_apply g i (pivot i) j]
  exact (norm_le_entryNorm _ _ _).trans (hProj i)

end Langlands.HarmonicAnalysis.UnitConjugation
