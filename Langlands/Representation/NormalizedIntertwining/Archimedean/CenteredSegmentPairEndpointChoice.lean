import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction

/-! # Extremal endpoint choice for two centered segments -/

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining.Archimedean

open private lowerEndpoint upperEndpoint UnseparatedPair from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction

/-- In the order of the two inducing blocks, one can restore an extremal
entry on its own side, or across the other block with a gap less than one. -/
def CenteredSegmentPairEndpointChoiceStatement : Prop :=
  ∀ (k : Fin 2 → ℕ) (x : Fin 2 → ℂ), UnseparatedPair k x →
    let a := lowerEndpoint k x
    let b := upperEndpoint k x
    (b 1 ≤ b 0 ∧ (b 1 = b 0 → a 1 ≤ a 0)) ∨
    (b 0 ≤ b 1 ∧ (b 0 = b 1 → a 0 ≤ a 1) ∧ b 1 - b 0 < 1) ∨
    (a 1 ≤ a 0 ∧ (a 1 = a 0 → b 1 ≤ b 0)) ∨
    (a 0 ≤ a 1 ∧ (a 0 = a 1 → b 0 ≤ b 1) ∧ a 1 - a 0 < 1)

theorem centeredSegmentPairEndpointChoice : CenteredSegmentPairEndpointChoiceStatement := by
  intro k x h a b
  change ¬ SegmentEndpointsSeparated (a 0) (b 0) (a 1) (b 1) at h
  by_cases hband : b 1 < b 0 + 1
  · have hgap : b 1 - b 0 < 1 := sub_lt_iff_lt_add.mpr (by simpa [add_comm] using hband)
    rcases lt_trichotomy (b 1) (b 0) with hlt | heq | hgt
    · exact Or.inl ⟨hlt.le, fun hab => (hlt.ne hab).elim⟩
    · rcases le_total (a 1) (a 0) with ha | ha
      · exact Or.inl ⟨heq.le, fun _ => ha⟩
      · exact Or.inr (Or.inl ⟨heq.ge, fun _ => ha, hgap⟩)
    · exact Or.inr (Or.inl ⟨hgt.le, fun hab => (hgt.ne hab).elim, hgap⟩)
  · have hb := le_of_not_gt hband
    rcases lt_or_ge (a 1) (a 0) with ha | ha
    · exact Or.inr (Or.inr (Or.inl ⟨ha.le, fun hab => (ha.ne hab).elim⟩))
    · have hgap : a 1 - a 0 < 1 := by
        by_contra! hgap
        exact h (Or.inr ⟨by linarith, hb⟩)
      exact Or.inr (Or.inr (Or.inr ⟨ha, fun _ => by linarith, hgap⟩))

end Langlands.NormalizedIntertwining.Archimedean
