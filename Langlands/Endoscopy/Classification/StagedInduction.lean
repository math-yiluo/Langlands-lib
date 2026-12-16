import Langlands.Endoscopy.Classification.Induction

/-! # Simultaneous packet induction by standard degree -/

namespace Langlands.Endoscopy.Classification

universe u

/-- Assemble the nine steps, deriving the tempered inputs across families
before using the co-tempered step at the current degree. -/
theorem stagedInduction (W : Type u) [Group W] [TopologicalSpace W] :
    StagedInductionStatement W := by
  intro descent C steps G
  refine descent.1.induction (C := C.Conclusion) G ?_
  intro G below
  -- Only the early steps are needed at other indices of the same degree.
  have early : ∀ H : Index (Quadratic W), H.degree ≤ G.degree →
      C.restrictedComparison H ∧ C.TemperedStage H := by
    intro H hHG
    have belowH : C.Below H := fun K hKH => below K (Nat.lt_of_lt_of_le hKH hHG)
    have restricted := steps.restricted H belowH
    exact ⟨restricted, steps.tempered H belowH restricted⟩
  obtain ⟨restricted, tempered⟩ := early G (Nat.le_refl _)
  have smaller : C.SmallerPackets G := by
    intro H hHG
    obtain ⟨_, _, _, _, _, _, _, allH, _⟩ := below H hHG
    exact allH
  have h1104 : C.Hypothesis1104 G := ⟨fun ψ ht => (tempered ψ ht).1, smaller⟩
  have levi : C.LeviPackets G := fun M => smaller M.residual (descent.2 G M).1
  have h511 : C.Hypothesis511 G := by
    intro H hHG ψ ht
    obtain ⟨⟨character, _⟩, members⟩ := (early H hHG).2 ψ ht
    exact ⟨character, members⟩
  have co := steps.co G h1104 levi h511
  have relations := steps.bridge G h1104 co (steps.prepare G h1104 co)
  have allG : C.AllParameters G := by
    intro ψ
    by_cases ht : G.Tempered ψ
    · exact (tempered ψ ht).1
    by_cases hc : G.CoTempered ψ
    · exact relations ψ hc
    exact steps.general G below restricted tempered co relations ψ ht hc
  have late := steps.late G below allG
  have unitary := steps.unitarity G below allG late
  exact ⟨restricted, tempered, h1104, levi, h511, co, relations, allG, late, unitary,
    steps.finalComparison G below restricted allG unitary⟩

end Langlands.Endoscopy.Classification
