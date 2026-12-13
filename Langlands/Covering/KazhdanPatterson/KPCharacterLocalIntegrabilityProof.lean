import Langlands.Covering.KazhdanPatterson.KPCoverCharacterReduction
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupInvariantFourierBound

/-! # Local integrability and discriminant bounds for Kazhdan–Patterson characters -/

namespace Langlands.KazhdanPatterson

open HarmonicAnalysis UnitConjugation FourierBoundReduction

/-- The locally integrable character and its regular values for the Kazhdan–Patterson cover. -/
theorem kpCharacterLocalIntegrability : KPCharacterLocalIntegrabilityStatement := by
  apply kpCharacterLocalIntegrability_of_subgroupFourierBounds
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ Γ hΓ hfin hcomm ψ B hB μ ω hω T hT
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  obtain ⟨Θ, _, hD, hW⟩ := subgroupInvariantFourierBound F A Γ hΓ hfin hcomm ψ B hB μ ω hω T hT
  refine ⟨Θ, hD, ?_⟩
  simpa only [WeightedBoundedOnCompacts, adjointEtaWeight,
    absE_toReal_eq_residueNormalizedAbsoluteValue] using hW

end Langlands.KazhdanPatterson
