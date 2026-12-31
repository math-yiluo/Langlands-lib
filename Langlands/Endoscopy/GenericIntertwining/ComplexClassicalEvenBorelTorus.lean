import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalPrincipalSeries

/-! # Diagonal coordinates for the Borel Levi of the complex even orthogonal group -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SelfDualBlocks ClassicalForm
open scoped _root_.Matrix _root_.Matrix.Norms.Operator

variable (m : ℕ)

/-- A tuple of nonzero complex numbers gives the diagonal isometry whose second half
consists of the inverses in reverse order. -/
def evenBorelTorus : (Fin (m + 1) → ℂˣ) →* (evenBorel m).pair.leviSubgroup :=
  ((diagonal .sp).codRestrict (evenSO m true ℂ) (diagonal_mem_evenSO m)).codRestrict
    (evenBorel m).pair.leviSubgroup fun t => by
      apply ((evenBorel m).mem_levi_iff_of_scalar (evenBorel_scalar m) _).mpr
      intro i j hij
      exact Matrix.diagonal_apply_ne _ fun h => hij (congrArg (borelLabel _) h)

theorem continuous_evenBorelTorus : Continuous (evenBorelTorus m) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun t : Fin (m + 1) → ℂˣ =>
    Matrix.diagonal fun x => (weight .sp x t : ℂ)
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro x
  rcases coord_cases .sp x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h, h'⟩
  · simp only [weight_row_eq]
    exact Units.continuous_val.comp (continuous_apply i)
  · simp only [weight_rev_row]
    exact Units.continuous_coe_inv.comp (continuous_apply i)
  · exact (sp_not_middle x h h').elim

/-- The diagonal coordinates in the first half of the defining representation. -/
def evenBorelEntry (g : (evenBorel m).pair.leviSubgroup) (i : Fin (m + 1)) : ℂˣ :=
  diagonalUnits (evenBorel m).pair.leviSubgroup
    (fun _ hg _ _ h => evenBorel_levi_offDiag m hg h) g (row .sp i)

theorem evenBorelEntry_apply (g : (evenBorel m).pair.leviSubgroup) (i : Fin (m + 1)) :
    (evenBorelEntry m g i : ℂ) = g.val.val.val (row .sp i) (row .sp i) := rfl

private theorem evenBorel_diag_mul_rev (g : (evenBorel m).pair.leviSubgroup)
    (x : Index .sp (m + 1)) :
    g.val.val.val x x * g.val.val.val x.rev x.rev = 1 := by
  have hd : g.val.val.val.IsDiag := fun _ _ h => evenBorel_levi_offDiag m g.property h
  have hg := (mem_isometries (evenGram m true ℂ) g.val.val).mp g.val.property.1
  rw [evenGram_eq, ← hd.diagonal_diag, Matrix.diagonal_transpose] at hg
  have h := congrArg (fun A : Mat .sp (m + 1) ℂ => A x x.rev) hg
  simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diag_apply, evenForm,
    Matrix.of_apply, ↓reduceIte, mul_one] using h

theorem evenBorelTorus_entry (g : (evenBorel m).pair.leviSubgroup) :
    evenBorelTorus m (evenBorelEntry m g) = g := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  change Matrix.diagonal (fun x => (weight .sp x (evenBorelEntry m g) : ℂ)) = g.val.val.val
  have hd : g.val.val.val.IsDiag := fun _ _ h => evenBorel_levi_offDiag m g.property h
  refine Eq.trans ?_ hd.diagonal_diag
  congr 1
  funext x
  rw [Matrix.diag_apply]
  rcases coord_cases .sp x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h, h'⟩
  · rw [weight_row_eq, evenBorelEntry_apply]
  · rw [weight_rev_row]
    apply mul_left_cancel₀ (evenBorelEntry m g i).ne_zero
    rw [Units.mul_inv, evenBorelEntry_apply, evenBorel_diag_mul_rev]
  · exact (sp_not_middle x h h').elim

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
