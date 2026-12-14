import Langlands.Representation.RealReductive.CartanSphericalOrbitalBound
import Langlands.Representation.RealReductive.TemperedCharacterBasicInequalityProof
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalDensityRankOneStatement
import Langlands.Representation.RealReductive.TemperedOrbitalSeparationRankOneStatement
import Langlands.Representation.RealReductive.InvariantIntegralRegularityRankOneProof
import Langlands.Representation.RealReductive.InvariantIntegralRegularityProof
import Langlands.Representation.RealReductive.TemperedCharacterWeightComparisonProof
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientCharacterPairingReductionProof
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientDecayProof
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalDensityReductionCore
import Langlands.Representation.RealReductive.TemperedCharacterTraceOrderZeroReductionProof
import Langlands.Representation.RealReductive.XiSquareWeightIntegrable

/-! # Character weights and orbital density for groups with connected real points -/

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open MeasureTheory
open private basicInequality_on_zeroGroup from
  Langlands.Representation.RealReductive.TemperedCharacterWeightComparisonProof

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

/-- Polynomial growth of normalized tempered characters on the regular part of each
θ-stable Cartan, with a common exponent for the Cartans of a given character. -/
def HasTemperedCartanGrowth [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  ∀ (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (π : HilbertRepresentation.{v,w} G)
    (χ : R.splitComponent →* ℂˣ) (Θ : R.zeroGroup → ℂ),
    π.IsIrreducible → IsTempered R π μ →
    (∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x) →
    IsRegularCharacterFunction π χ μ Θ →
    ∃ b : ℝ, 0 ≤ b ∧ ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s : R.cartanSubgroup 𝔥, R.IsRegular (s : G) →
        Real.sqrt |R.weylDiscriminant (s : G)| * ‖Θ (s : R.zeroGroup)‖ ≤
          C * (1 + R.cartanLength (s : G)) ^ b

theorem hasTemperedCartanGrowth_of_innerType
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (hI : R.IsInnerType) :
    HasTemperedCartanGrowth.{u,v,w} R := by
  intro μ hμ π χ Θ hi ht hs hΘ
  obtain ⟨C, b, hC, hb, h⟩ := basicInequality_on_zeroGroup R hI
    (temperedCharacterBasicInequality _) μ π χ Θ hi ht hs hΘ
  exact ⟨b, hb, fun _ _ => ⟨C, hC, fun _ => h _⟩⟩

theorem temperedCharacterWeightIntegrable_of_connectedRealPoints_rankOne
    [m : MeasurableSpace R.zeroGroup] [hB : BorelSpace R.zeroGroup]
    (hc : R.IsConnectedRealPoints) (hr : R.HasSplitRankAtMostOne) :
    TemperedCharacterWeightIntegrableStatement.{u,v,w} R := by
  have he : m = borel R.zeroGroup := hB.measurable_eq
  subst m
  intro hI d μ hμ π χ Θ hi ht hs hΘ
  have hAct : ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x := by
    simpa only [Units.val_inv_eq_inv_val] using hs
  let : Nontrivial π.Space := hi.1
  have hχ : Continuous χ := Units.isEmbedding_val₀.continuous_iff.mpr
    (continuous_splitCharacter_of_action π χ hAct)
  obtain ⟨b, hb, h⟩ := R.hasTemperedCartanGrowth_of_innerType hI μ π χ Θ hi ht hAct hΘ
  exact exists_integrable_mul_sphericalXiWeight_of_rankOneOrbitalEstimate
    invariantIntegralRegularityRankOne hc hr d hχ hΘ hb h

theorem temperedCharacterWeightIntegrable_of_connectedRealPoints
    [m : MeasurableSpace R.zeroGroup] [hB : BorelSpace R.zeroGroup]
    (hc : R.IsConnectedRealPoints) :
    TemperedCharacterWeightIntegrableStatement.{u,v,w} R := by
  have he : m = borel R.zeroGroup := hB.measurable_eq
  subst m
  intro hI d μ hμ π χ Θ hi ht hs hΘ
  have hAct : ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x := by
    simpa only [Units.val_inv_eq_inv_val] using hs
  let : Nontrivial π.Space := hi.1
  have hχ : Continuous χ := Units.isEmbedding_val₀.continuous_iff.mpr
    (continuous_splitCharacter_of_action π χ hAct)
  obtain ⟨b, hb, h⟩ := R.hasTemperedCartanGrowth_of_innerType hI μ π χ Θ hi ht hAct hΘ
  exact exists_integrable_mul_sphericalXiWeight_of_invariantIntegralRegularity
    invariantIntegralRegularity hc d hχ hΘ hb h

/-- The character weight estimate also suffices to pass from orbital separation to
orbital density for normalized inverse coefficients. -/
theorem orbitalDensity_of_characterWeight_and_separation
    (hWeight : R.IsConnectedRealPoints → TemperedCharacterWeightIntegrableStatement.{u,v,w'} R)
    (hSep : TemperedOrbitalSeparationStatement.{u,v,w'} R) :
    DiscreteSeriesCoefficientOrbitalDensityStatement.{u,v,w,w'} R := by
  intro hc
  have hw := hWeight hc
  have hPair : DiscreteSeriesCoefficientCharacterPairingStatement.{u,v,w,w'} R :=
    discreteSeriesCoefficientCharacterPairingReduction R (discreteSeriesCoefficientDecay R) hw
      (temperedCharacterTraceOrderZeroReduction R hw) xiSquareWeightIntegrable
  exact discreteSeriesCoefficientOrbitalDensity_of_temperedOrbitalSeparation R
    (discreteSeriesCoefficientDecay R) hPair hSep hc

theorem orbitalDensityRankOne_of_separation
    (hSep : TemperedOrbitalSeparationRankOneStatement.{u,v,w'} R) :
    DiscreteSeriesCoefficientOrbitalDensityRankOneStatement.{u,v,w,w'} R :=
  fun hr => R.orbitalDensity_of_characterWeight_and_separation
    (fun hc => R.temperedCharacterWeightIntegrable_of_connectedRealPoints_rankOne hc hr) (hSep hr)

theorem orbitalDensity_of_separation
    (hSep : TemperedOrbitalSeparationStatement.{u,v,w'} R) :
    DiscreteSeriesCoefficientOrbitalDensityStatement.{u,v,w,w'} R :=
  R.orbitalDensity_of_characterWeight_and_separation
    R.temperedCharacterWeightIntegrable_of_connectedRealPoints hSep

end Langlands.RealReductive.RealReductiveGroup
