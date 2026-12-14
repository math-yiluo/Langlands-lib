import Langlands.Covering.KazhdanPatterson.KPStarCharacterDeterminationReductionProof
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportProof
import Langlands.Covering.KazhdanPatterson.KPCoverCharacterReduction

/-! # Determination of genuine representations by star values -/

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

set_option maxHeartbeats 1200000 in
/-- A genuine irreducible admissible representation with fixed central character
is determined by its character on star lifts of regular powers. -/
theorem kpStarCharacterDetermination : KPStarCharacterDeterminationStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ K G D ε ω
  refine nonempty_iso_of_power_lift_values hn G D ε ω (kpTwistedStarMap hn K H c)
    (projection_kpTwistedStarMap hn K H c)
    (kpGoodRegularSupport F n hζ hn hA H hH r hr c hc ψ hψ) ?_
  intro V _ _ π hπ ir
  obtain ⟨Θ, hΘ, val, -⟩ := coverCharacterFunction G D hn hA π hπ ir
  exact ⟨Θ, hΘ, val⟩

end Langlands.KazhdanPatterson
