import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointDiscreteReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointComplexRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRealRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteInversionHolomorphy

/-! # Reduction of the discrete-series point assertions to ordered image inclusion -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

theorem realDiscreteSeriesStrictStripRegularity : DiscreteSeriesStrictStripRegularityFor ℝ
    realParameterSystem := by
  intro a N B π hπ σ s hs
  exact realDiscreteInversionHolomorphy a N B π hπ σ s fun p hp =>
    hs p.1 p.2 ((mem_permutationInversions_iff _ _ _).mp hp).1

/-- In both archimedean fields the point assertions follow from the
reverse image inclusion for a decreasing fine source. -/
def DiscreteSeriesPointOrderedReductionStatement : Prop :=
  DiscreteSeriesSegmentImageInclusionFor ℝ realParameterSystem (fun _ z => Antitone fun j => (z j).re) →
  DiscreteSeriesSegmentImageInclusionFor ℂ complexParameterSystem (fun _ z => Antitone fun j => (z j).re) →
  DiscreteSeriesSegmentDiagramAtPointStatement

theorem discreteSeriesPointOrderedReduction : DiscreteSeriesPointOrderedReductionStatement := by
  intro hReal hComplex
  constructor
  · refine discreteSeriesSegmentDiagramAtPointFor_of_ordered_discrete
      (discreteSeriesRestrictedCocycle_of_normalized realDiscreteSeriesNormalizedCocycle)
      realDiscreteSeriesStrictStripRegularity ?_ realDiscreteSeriesSegmentRealization
      hReal discreteSeriesQuotientRegularityViaImages.1
    intro a N B π hπ σ s hs
    exact realDiscreteInversionHolomorphy a N B π hπ σ s fun p hp =>
      lt_of_lt_of_le (show (-1 : ℝ) < 0 by norm_num) (hs p hp)
  · exact complexDiscreteSeriesPointReduction complexDiscreteSeriesSegmentRealization hComplex

end Langlands.NormalizedIntertwining.Archimedean
