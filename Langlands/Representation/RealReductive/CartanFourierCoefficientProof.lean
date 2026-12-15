import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterProof
import Langlands.Representation.RealReductive.ConnectedCharacterWeight
import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof
import Langlands.Representation.RealReductive.CartanUnitaryEllipticOccurrence
import Langlands.Representation.RealReductive.FullSliceDiscreteSeriesParametrization
import Langlands.Representation.RealReductive.HullTorusCentralizerProof
import Langlands.Representation.RealReductive.InducedCartanCharacterProof
import Langlands.Representation.RealReductive.InvariantIntegralExtensionProof
import Langlands.Representation.RealReductive.LanglandsDecompositionProof

/-! # General Cartan Fourier coefficients -/

set_option autoImplicit false

open Langlands.Archimedean MeasureTheory

namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

private theorem generalCoefficient
    (hExt : InvariantIntegralExtensionStatement.{u, v})
    (hBasic : letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      letI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      BasicImaginaryTemperedStatement.{u, v, w} R)
    (hExpansion : ∀ P : ParabolicPair R,
      DiscreteSeriesCartanExpansionStatement.{u, v, w} P.leviGroup)
    (hParam : ∀ (P : ParabolicPair R) (hc : P.leviGroup.IsConnectedRealPoints),
      let hI := connectedRealPointsInnerType A P.leviSubgroup P.leviGroup hc
      DiscreteSeriesParametrizationStatement.{u, v, w}
        (P.leviGroup.zeroReductive hI).identityComponent)
    (hLimit : ∀ (P : ParabolicPair R) (hc : P.leviGroup.IsConnectedRealPoints),
      let hI := connectedRealPointsInnerType A P.leviSubgroup P.leviGroup hc
      NondegenerateLimitExistenceStatement.{u, v, w}
        (P.leviGroup.zeroReductive hI).identityComponent) :
    CartanFourierCoefficientStatement.{u, v, w} R :=
  cartanFourierCoefficient_of_ellipticCharacterData langlandsDecomposition hBasic harishChandraRegularCharacter
    R.temperedCharacterWeightIntegrable_of_connectedRealPoints
    R.temperedCharacterWeightIntegrable_of_connectedRealPoints (inducedCartanCharacter R) hExt hullTorusCentralizer hExpansion
    (unitaryEllipticOccurrenceOnLevisReduction harishChandraRegularCharacter hParam hLimit)

theorem cartanFourierCoefficient (R : RealReductiveGroup A G) :
    CartanFourierCoefficientStatement.{u, v, w} R := by
  refine generalCoefficient invariantIntegralExtension ?_ (fun _ => cartanExpansion _)
    (fun _ _ => discreteSeriesParametrization _) (fun _ _ => cartanLimitExistence _)
  let : MeasurableSpace (⊤ : Subgroup G) := borel _
  let : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
  exact basicImaginaryTempered R

end Langlands.RealReductive
