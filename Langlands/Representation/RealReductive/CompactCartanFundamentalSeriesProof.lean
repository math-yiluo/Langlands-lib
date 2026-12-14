import Langlands.Representation.RealReductive.ZuckermanMiddleUnitarity
import Langlands.Representation.RealReductive.ZuckermanIrreducibility

/-! # The fundamental series for a compact Cartan and its upward translations -/

namespace Langlands.RealReductive

universe u v

set_option maxHeartbeats 1200000 in
/-- Middle Verma cohomology gives the fundamental series throughout a chamber,
with all dominant upward translations of the same initial module. -/
theorem compactCartanFundamentalSeries : CompactCartanFundamentalSeriesStatement.{u,v} := by
  apply Zuckerman.fundamentalSeries_of_family
  intro A _ _ _ _ _ G _ _ _ R _ _ 𝔱 ht Δ hd
  obtain ⟨X₀, hX, hΔ⟩ := hd
  refine ⟨X₀, R.complexCartanInK ht, (R.compactPositiveRootsFinset ht ⟨X₀, hX, hΔ⟩).card,
    hX, hΔ, ?_⟩
  apply Zuckerman.fundamentalSeriesFamily_of_unitaryMiddle R ht hX hΔ
  intro lam _ hp hint _
  exact Zuckerman.middleVermaModule_unitarizable R ht hX hΔ lam hp hint

end Langlands.RealReductive
