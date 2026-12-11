import Langlands.Representation.RealReductive.InducedCharacterDistributionRankOneStatement
import Langlands.Representation.RealReductive.InducedCharacterFiniteDimensionalDistribution
import Langlands.Representation.RealReductive.InducedCharacterFullLeviDistribution

/-! # The induced character distribution in split rank at most one -/

noncomputable section

open Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure
open scoped Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

/-- The induced class function represents the distribution character in split rank at most one. -/
theorem inducedCharacterDistributionRankOne (R : RealReductiveGroup A G) :
    InducedCharacterDistributionRankOneStatement.{u, v, w} R := by
  intro hRank hR P δ ν hδ μM hμM χM Θδ hΘ χ _ μ hμ f hf
  rcases lt_or_eq_of_le P.lieSplitComponent_le_splitLiePart with hp | hp
  · let : FiniteDimensional ℂ δ.Space :=
      hδ.finiteDimensional (P.isCompact_zeroLeviSubgroup_of_splitRankAtMostOne hRank hp)
    let := moduleNormedRing A
    let := moduleNormedAlgebra A
    let := R.locallyCompactSpace_zeroGroup
    let : LocallyCompactSpace P.leviSlice := P.isClosed_leviSlice.locallyCompactSpace
    let : LocallyCompactSpace P.nilradicalSubgroup :=
      P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
    let : MeasurableSpace P.nilradicalSubgroup := borel _
    let : BorelSpace P.nilradicalSubgroup := ⟨rfl⟩
    let μL : Measure P.leviSlice := haar
    let μN : Measure P.nilradicalSubgroup := haar
    exact P.inducedCharacterDistribution_of_finiteDimensional hR δ ν hδ.isUnitary hΘ μ μL μN ⟨f, hf⟩
  · have hI := connectedRealPointsInnerType A G R hR
    have hP := P.leviSubgroup_eq_top_of_splitLiePart_eq hI hp.symm
    exact P.inducedCharacterDistribution_of_fullLevi hP hR δ ν hδ.isUnitary hΘ μ hf

end Langlands.RealReductive
