import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterRankOneProof
import Langlands.Representation.RealReductive.ConnectedCharacterWeight
import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof
import Langlands.Representation.RealReductive.CartanFourierCoefficientReduction
import Langlands.Representation.RealReductive.CartanRankOneUnitaryOccurrence
import Langlands.Representation.RealReductive.FullSliceDiscreteSeriesParametrization
import Langlands.Representation.RealReductive.HullTorusCentralizerProof
import Langlands.Representation.RealReductive.InducedCartanCharacterRankOneProof
import Langlands.Representation.RealReductive.InvariantIntegralExtensionRankOneProof
import Langlands.Representation.RealReductive.LanglandsDecompositionProof

/-! # Rank-one Cartan Fourier coefficients -/

set_option autoImplicit false

open Langlands.Archimedean MeasureTheory

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

private theorem rankOneCoefficient
    (hExt : InvariantIntegralExtensionRankOneStatement.{u, v})
    (hBasic : letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      letI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      BasicImaginaryTemperedStatement.{u, v, w} R)
    (hExpansion : ∀ P : ParabolicPair R,
      DiscreteSeriesCartanExpansionRankOneStatement.{u, v, w} P.leviGroup)
    (hOccurrence : ∀ P : ParabolicPair R,
      DiscreteSeriesCartanOccurrenceRankOneStatement.{u, v, w} P.leviGroup)
    (hAmbientExpansion : DiscreteSeriesCartanExpansionRankOneStatement.{u, v, w} R)
    (hParam : ∀ hc : R.IsConnectedRealPoints,
      DiscreteSeriesParametrizationStatement.{u, v, w}
        (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent)
    (hLimit : ∀ hc : R.IsConnectedRealPoints,
      NondegenerateLimitExistenceRankOneStatement.{u, v, w}
        (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent) :
    CartanFourierCoefficientRankOneStatement.{u, v, w} R := by
  intro hRank hR
  have hRegular (hc : R.IsConnectedRealPoints) :
      DiscreteSeriesRegularParameterExistenceOnFullSliceStatement.{u, v, w}
        (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent := by
    let hI := connectedRealPointsInnerType A G R hc
    exact (R.zeroReductive hI).identityComponent.fullSliceRegularParameterExistence_of_discreteSeriesParametrization
      (Bridge.isInnerType_identityComponent _ (R.zeroReductive_isInnerType hI)) (hParam hc)
  exact cartanFourierCoefficientRankOne_of_ellipticCharacterData langlandsDecomposition hBasic
    harishChandraRegularCharacter
    (R.temperedCharacterWeightIntegrable_of_connectedRealPoints_rankOne hR hRank)
    (R.temperedCharacterWeightIntegrable_of_connectedRealPoints_rankOne hR hRank)
    (inducedCartanCharacterRankOne R) hExt hullTorusCentralizer hExpansion hOccurrence
    hAmbientExpansion (fun hr hc => R.hasUnitaryEllipticOccurrence_of_rankOneExistence hr hc harishChandraRegularCharacter
      (hRegular hc) (hLimit hc)) hRank hR

theorem cartanFourierCoefficientRankOne (R : RealReductiveGroup A G) :
    CartanFourierCoefficientRankOneStatement.{u, v, w} R := by
  refine rankOneCoefficient invariantIntegralExtensionRankOne ?_
    (fun _ => cartanExpansionRankOne _) (fun _ => cartanOccurrenceRankOne _)
    (cartanExpansionRankOne R) (fun _ => discreteSeriesParametrization _)
    (fun _ => cartanLimitExistenceRankOne _)
  let : MeasurableSpace (⊤ : Subgroup G) := borel _
  let : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
  exact basicImaginaryTempered R

end Langlands.RealReductive
