import Langlands.Endoscopy.Nonstandard.NgoRealization
import Langlands.Endoscopy.Nonstandard.FullLeviTransferProof

/-! # Ngô's theorem gives the full-Levi Laurent identity: proof -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo.Nonstandard

attribute [local instance] LocalPair.field LocalPair.valuation LocalPair.topology
  LocalPair.localField LocalPair.baseField LocalPair.algebra LocalPair.group
  cameral_isAffine cameral_locallyOfFiniteType

/-- Realizing the full-Levi Laurent families by Ngô's local pairs, with a
common multiple of the two stable Lie integrals, turns Ngô's Theorem 1.12.7
into the Laurent identity at the full Levi pair, where the coefficient is one. -/
theorem ngoFullLeviReduction : NgoFullLeviReductionStatement := by
  intro h hNgo A B ψ Γ _ _ ρ M h₁ h₂ k _ _ hk π V _ _ _ e A₁ A₂ p _ _ hp hΓ he
  obtain ⟨X, Y, hX, hY, hXu, hYu, hR⟩ := h M h₁ h₂ k hk π A₁ A₂ p hp hΓ he
  refine ⟨X, Y, hX, hY, hXu, hYu, fun mx ny _ _ _ _ b c hbc => ?_⟩
  obtain ⟨P, -, -, -, -, dt, du, _, _, d, hm, hs, ht⟩ := hR mx ny b c hbc
  rw [FullLeviTransferProof.coefficient_eq_one M h₁ h₂, Rat.cast_one, one_mul, hs, ht]
  exact congrArg (d * ·) (hNgo P dt du hm)

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
