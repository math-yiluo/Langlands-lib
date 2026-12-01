import Langlands.Correspondence.Laumon.VanishingCycles
import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle
import Langlands.Correspondence.Laumon.VanishingCyclesPointedRestriction
import Langlands.Correspondence.Laumon.VanishingCyclesCoefficientExchange
import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeCoefficients
import Langlands.Tactic.ExactModProofsReducible

/-!
# Proper exchange, pointed local restriction and coefficient compatibility of vanishing cycles

This module proves `VanishingCyclesProperExchangeStatement` (module
`Langlands.Correspondence.Laumon.VanishingCycles`) by collecting its four parts:

* the proper exchange of the vanishing-cycles triangles,
  `exists_vanishingCyclesProperExchange` and `isIso_hom₃_of_vanishingCyclesProperExchange`
  (module `Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle`);
* the pointed local restriction, `exists_pointedRestriction`
  (module `Langlands.Correspondence.Laumon.VanishingCyclesPointedRestriction`);
* the compatibility of the base change map and of the pushforward exchange of nearby cycles with
  the coefficient comparisons, `baseChangeMap_extendScalars` and
  `pushforwardExchange_extendScalars`
  (module `Langlands.Correspondence.Laumon.VanishingCyclesCoefficientExchange`);
* the proper exchange with changed coefficients, `exists_properExchange_extendScalars`
  (module `Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeCoefficients`).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- Proper exchange and pointed local restriction of the vanishing-cycles triangles on strict
charts, and the compatibility of the proper exchange with changes of coefficients. -/
theorem vanishingCyclesProperExchange : VanishingCyclesProperExchangeStatement.{u} := by
  intro Λ _ _ k _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A₁ A₂ _ _ ι₁ ι₂ X₁ X₂ f₁ f₂ a a' φ hφ sq K
    obtain ⟨θ, h₁, h₂⟩ := exists_vanishingCyclesProperExchange Λ φ hφ sq K
    refine ⟨θ, ?_, ?_, isIso_hom₃_of_vanishingCyclesProperExchange Λ K θ⟩
    · exact_mod_proofs_reducible h₁
    · exact_mod_proofs_reducible h₂
  · intro A _ ι X f B F _ _ x
    exact_mod_proofs_reducible exists_pointedRestriction Λ f x B
  · intro Λ' _ _ α _ A₁ A₂ _ _ ι₁ ι₂ X₁ X₂ f₁ f₂ a a' φ _ sq K
    refine ⟨?_, ?_⟩
    · exact_mod_proofs_reducible baseChangeMap_extendScalars α sq K
    · exact_mod_proofs_reducible pushforwardExchange_extendScalars α φ K
  · intro Λ' _ _ α _ A₁ A₂ _ _ ι₁ ι₂ X₁ X₂ f₁ f₂ a a' φ _ sq S₁ S₂ hS₁ hS₂ K θ hθ hρ hc
    exact_mod_proofs_reducible exists_properExchange_extendScalars α φ sq hS₁ hS₂ K θ hθ hρ hc

end Langlands.Henniart.Laumon
