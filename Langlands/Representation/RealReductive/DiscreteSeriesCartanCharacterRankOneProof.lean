import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof
import Langlands.Representation.RealReductive.BasicImaginaryTemperedProof
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationProof
import Langlands.Representation.RealReductive.FullSliceDiscreteSeriesParametrization
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.NondegenerateLimitRealization
import Langlands.Representation.RealReductive.DiscreteSeriesCartanExpansionFromModels
import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterReductionProof
import Langlands.Representation.RealReductive.DiscreteSeriesCartanVanishingReductionProof
import Langlands.Representation.RealReductive.DiscreteSeriesCartanOccurrenceRankOneReduction
import Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterNumeratorRankOneProof
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorRankOneProof
import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterRankOneStatement

set_option autoImplicit false
namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

open Langlands.Archimedean

theorem cartanLimitExistenceRankOne : NondegenerateLimitExistenceRankOneStatement.{u,v,w} R := by
  apply R.nondegenerateLimitExistenceRankOne_of_unitaryRealizations
  · intro _ hc
    exact R.fullSliceRegularParameterExistence_of_discreteSeriesParametrization
      R.isInnerType_of_connectedSpace (discreteSeriesParametrization R) hc
  · intro _ hc
    exact R.hasUnitaryLimitRealizations_of_temperedRealization
      (connectedLimitInductionReduction connectedNondegenerateLimitIrreducible
        connectedIrreducibleLimitCoefficients connectedBifiniteDiscreteSeriesInduction)

theorem cartanExpansionRankOne : DiscreteSeriesCartanExpansionRankOneStatement.{u,v,w} R :=
  fun _ => discreteSeriesCartanExpansion_of_semisimpleParametrization R
    (fun _ => compactCentreDerivedProduct _) (fun _ => semisimpleDiscreteSeriesParametrization _)

theorem cartanOccurrenceRankOne : DiscreteSeriesCartanOccurrenceRankOneStatement.{u,v,w} R := by
  refine discreteSeriesCartanOccurrenceRankOneReduction R harishChandraRegularCharacter ?_
    (fun _ => cartanLimitExistenceRankOne _) (limitOfDiscreteSeriesCompactCartanCharacterRankOne R)
  intro hc
  let hI := connectedRealPointsInnerType A G R hc
  exact (R.zeroReductive hI).identityComponent.fullSliceRegularParameterExistence_of_discreteSeriesParametrization
    (Bridge.isInnerType_identityComponent _ (R.zeroReductive_isInnerType hI))
    (discreteSeriesParametrization _)

theorem discreteSeriesCartanCharacterRankOne : DiscreteSeriesCartanCharacterRankOneStatement.{u,v,w} R := by
  intro hr
  have ha := cartanExpansionRankOne.{u,v,w} R hr
  exact discreteSeriesCartanCharacterReduction R ha (discreteSeriesCartanParameterNumeratorRankOne R hr)
    (limitOfDiscreteSeriesCartanNumeratorRankOne R hr) (discreteSeriesCartanVanishingReduction R ha)
    (cartanOccurrenceRankOne R hr)

end Langlands.RealReductive
