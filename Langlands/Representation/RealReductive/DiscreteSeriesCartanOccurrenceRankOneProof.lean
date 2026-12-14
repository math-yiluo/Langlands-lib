import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof
import Langlands.Representation.RealReductive.BlattnerCartanTraceProof
import Langlands.Representation.RealReductive.CompactCartanFundamentalSeriesProof
import Langlands.Representation.RealReductive.DiscreteSeriesCartanOccurrenceRankOneReduction
import Langlands.Representation.RealReductive.FullSliceFundamentalSeries
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCompactCartanCharacterRankOneProof
import Langlands.Representation.RealReductive.StrictRegularSeedFromBlattner

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem discreteSeriesCartanOccurrenceRankOne (R : RealReductiveGroup A G) :
    DiscreteSeriesCartanOccurrenceRankOneStatement.{u, v, w} R := by
  refine discreteSeriesCartanOccurrenceRankOneReduction R harishChandraRegularCharacter ?_ ?_
    (limitOfDiscreteSeriesCompactCartanCharacterRankOne R)
  · intro hc
    exact RealReductiveGroup.fullSliceRegularParameterExistence_of_fundamentalSeries _
      compactCartanFundamentalSeries (blattnerCartanTrace _)
  · intro hc
    let S := (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent
    apply S.nondegenerateLimitExistenceRankOne_of_strictRegularSeeds
    intro _ hconn
    exact S.hasStrictRegularSeeds_of_blattnerModels
      (fun _ ht => RealReductiveGroup.hasBlattnerModels_of_fundamentalSeries ht compactCartanFundamentalSeries)
      (blattnerCartanTrace S)

end Langlands.RealReductive
