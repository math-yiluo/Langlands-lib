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
import Langlands.Representation.RealReductive.CartanUnitaryEllipticOccurrence
import Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterNumeratorProof
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorProof

set_option autoImplicit false
namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

open Langlands.Archimedean RealReductiveGroup
open private exists_unitaryEllipticCartanLimit_of_singularDifferential from
  Langlands.Representation.RealReductive.CartanUnitaryEllipticOccurrence

theorem cartanLimitExistence : NondegenerateLimitExistenceStatement.{u,v,w} R := by
  apply R.nondegenerateLimitExistence_of_unitaryRealizations
  · intro hc
    exact R.fullSliceRegularParameterExistence_of_discreteSeriesParametrization
      R.isInnerType_of_connectedSpace (discreteSeriesParametrization R) hc
  · intro hc
    exact R.hasUnitaryLimitRealizations_of_temperedRealization
      (connectedLimitInductionReduction connectedNondegenerateLimitIrreducible
        connectedIrreducibleLimitCoefficients connectedBifiniteDiscreteSeriesInduction)

theorem cartanExpansion : DiscreteSeriesCartanExpansionStatement.{u,v,w} R :=
  discreteSeriesCartanExpansion_of_semisimpleParametrization R
    (fun _ => compactCentreDerivedProduct _) (fun _ => semisimpleDiscreteSeriesParametrization _)

private theorem cartanOccurrence : DiscreteSeriesCartanOccurrenceStatement.{u,v,w} R := by
  intro hc hI h hell P hP μ hμ η hη hNo
  let : μ.IsHaarMeasure := hμ
  obtain ⟨lam, hLam⟩ := R.exists_isRhoCoverDifferential hc hell.1 hP hη.1
  apply R.exists_cartanOccurrence_of_differential_cases hI hell.1.1 μ hLam
  · intro hReg
    have hRegular := (R.zeroReductive hI).identityComponent.fullSliceRegularParameterExistence_of_discreteSeriesParametrization
      (Bridge.isInnerType_identityComponent _ (R.zeroReductive_isInnerType hI))
      (discreteSeriesParametrization.{u,v,w} _)
    obtain ⟨δ, Θ, hDS, hΘ, hCoeff⟩ :=
      exists_ellipticCartanDiscreteSeries_of_regularDifferential hc hell hP harishChandraRegularCharacter
        hRegular μ hη hNo hLam hReg
    exact ⟨δ, 1, Θ, hDS, hΘ, hCoeff⟩
  · intro hSing
    obtain ⟨δ, Θ, hδ, _, hΘ, hCoeff⟩ :=
      exists_unitaryEllipticCartanLimit_of_singularDifferential hc hell hP harishChandraRegularCharacter
        (cartanLimitExistence.{u,v,w} _) μ hη hNo hLam hSing
    exact ⟨δ, 1, Θ, hδ, hΘ, hCoeff⟩

theorem discreteSeriesCartanCharacter : DiscreteSeriesCartanCharacterStatement.{u,v,w} R :=
  discreteSeriesCartanCharacterReduction R (cartanExpansion R) (discreteSeriesCartanParameterNumerator R)
    (limitOfDiscreteSeriesCartanNumerator R) (discreteSeriesCartanVanishingReduction R (cartanExpansion R))
    (cartanOccurrence R)

end Langlands.RealReductive
