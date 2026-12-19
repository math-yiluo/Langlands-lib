import Langlands.Endoscopy.Weighted.MatchingVanishing

/-! # Proof of the vanishing of the transferred sum -/

namespace Langlands.Endoscopy.Weighted

universe u v w

/-- Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.1 (1)
and the empty case of the proof of the proposition of §5.4: the transferred
sum vanishes when `γ` is not compact and when there is no diagram. -/
theorem matchingVanishingStatement_holds : MatchingVanishingStatement.{u, v, w} := by
  intro G X R _ _ B M locus δ connected Δ J unit compact γCompact diagram hreps hunit hconj
    hJ hcompact hdiagram
  have hzero : ∀ r, δ r ∉ compact → J r = 0 := fun r hr =>
    hJ r fun g hg => hr (hconj g (δ r) (hunit hg))
  refine ⟨fun hγ => ?_, fun hD => ?_⟩
  · refine Finset.sum_eq_zero fun r _ => ?_
    rw [hzero r fun hr => hγ (hcompact (δ r) (hreps.mem r) hr), mul_zero, zero_div]
  · refine Finset.sum_eq_zero fun r _ => ?_
    exact absurd (hdiagram ⟨δ r, hreps.mem r⟩) hD

end Langlands.Endoscopy.Weighted
