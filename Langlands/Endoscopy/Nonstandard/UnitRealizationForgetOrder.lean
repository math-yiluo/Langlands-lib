import Langlands.Endoscopy.Nonstandard.UnitTransferReduction
import Langlands.Endoscopy.Nonstandard.UnitRealizationProof

/-!
# Full Levi realization without a condition on the order of the common action

The realization with prescribed diagrams supplies all the required witnesses.
-/

namespace Langlands.Endoscopy.Nonstandard

/-- Retain the full Levi pair and both families while forgetting the condition
on the order of the acting group. -/
theorem unitRealizationOfPrescribedDiagrams : UnitRealizationStatement := by
  intro n
  obtain ⟨N, hN⟩ := PrescribedDiagrams.unitRealization n
  refine ⟨N, ?_⟩
  intro F K _ _ _ _ _ _ _ _ _ A B T hA hB hp hb M₁ M₂ hM₁ hM₂ dg dh hdg hdh f h hf hh
  obtain ⟨h2, hw, hl, hg, Γ, hΓ, hfin, ρ, M, π, V, hV, hIP, hfd, e, U, W,
      hfirst, hsecond, -, hU, hW, he, hmatch⟩ :=
    hN T hA hB hp hb M₁ M₂ hM₁ hM₂ dg dh hdg hdh f h hf hh
  exact ⟨h2, hw, hl, hg, Γ, hΓ, hfin, ρ, M, π, V, hV, hIP, hfd, e, U, W,
    hfirst, hsecond, hU, hW, he, hmatch⟩

end Langlands.Endoscopy.Nonstandard
