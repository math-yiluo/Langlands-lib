import Langlands.Endoscopy.CoTempered.RectangleWords
import Langlands.Representation.Classification.JuxtaposedNonadjacentPairIrreducible
import Langlands.Representation.Classification.JuxtaposedSwapLifting
import Langlands.Representation.Classification.TwoSupercuspidalNonadjacentIrreducibilityProof

/-! # Commuting the reversed row induction to the column induction -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered.MixedOperators.RectangleWords

open CategoryTheory GeneralLinear Classification Classification.JuxtaposedShuffle

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (D : F.TopologicalData)

/-- Normalized induction of the given nonnegative integral twists of `R`. -/
abbrev product {r m : ℕ} (hr : 0 < r)
    (R : letI := D.topology; SupercuspidalRep.{u,v} (F := F.Carrier) (n := r))
    (x : Fin m → ℕ) :
    letI := D.topology
    SmoothRep.{0,u,max u v} ℂ (GeneralLinear (m * r) F.Carrier) :=
  letI := D.topology
  (D.normalizedProductInductionFunctor.{u,v} (BlockShape.uniform m r hr)).obj
    (fun i => D.segmentFactor R.obj (x i : ℝ))

/-- Use `R` at exponent `-a/2` to place this isomorphism on the centered line. -/
theorem reverse_rows_iso_columns {r : ℕ} (hr : 0 < r)
    (R : letI := D.topology; SupercuspidalRep.{u,v} (F := F.Carrier) (n := r)) (a : ℕ) :
    letI := D.topology
    Nonempty (product D hr R (fun i : Fin (a + a) => rows i.rev) ≅
      product D hr R (columns (a := a))) := by
  let := D.topology
  let x : Fin (a + a) → ℕ := fun i => rows i.rev
  have swap := segmentFactor_swap_of_isIrreducible' (T := D) hr R
    (uniform_two_isIrreducible_of_nonadjacent D
      (twoSupercuspidalNonadjacentProductIrreducible F D) hr R)
  refine reorder_reverse_rows (a := a)
    (fun y => Nonempty (product D hr R x ≅ product D hr R y)) ⟨Iso.refl _⟩ ?_
  rintro y ⟨i, hi⟩ ⟨j, hj⟩ hij gap ⟨e⟩
  change i + 1 = j at hij
  subst j
  obtain ⟨s⟩ := swap (y ⟨i + 1, hj⟩) (y ⟨i, hi⟩) gap
  obtain ⟨t⟩ := uniform_adjacentSwap.{u,v} (T := D) hr
    (fun k => D.segmentFactor R.obj (y k : ℝ)) i hj ⟨s.symm⟩
  exact ⟨e ≪≫ t⟩

end Langlands.Endoscopy.CoTempered.MixedOperators.RectangleWords
