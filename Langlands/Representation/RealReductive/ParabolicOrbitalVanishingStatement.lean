import Langlands.Representation.RealReductive.CartanLeviQuotientMeasure
import Langlands.Representation.RealReductive.CentrallyFiniteFunctionConstantTermStatement
import Langlands.Representation.RealReductive.ParabolicNilradicalLangMap

/-! # Vanishing of an orbital integral in parabolic coordinates -/

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula RealReductiveGroup
open scoped ENNReal Langlands.RealReductive

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- The parabolic measure identity and injectivity of the nilradical Lang linear maps
imply orbital vanishing for center-finite smooth functions with rapid spherical decay. -/
def ParabolicOrbitalVanishingStatement (P : ParabolicPair R) : Prop :=
  ConstantTermXiEstimateStatement.{u,v} → R.IsInnerType →
  ∀ (d : R.IwasawaCoordinates) (f : G → ℂ), IsEnvelopingCenterFiniteFunction R f →
    RapidXiDecay d (fun g : R.zeroGroup => f g) →
    ∀ H : P.splitZeroPart, H ≠ 0 →
    ∀ (γ : R.zeroGroup) (t : P.leviGroup.zeroGroup) (Y : P.splitZeroPart),
    γ = P.leviZeroInclusion t * (P.splitZeroExp Y : R.zeroGroup) →
    (∀ l : P.leviGroup.zeroGroup, Function.Injective (P.nilradicalLangLinear
      (((l⁻¹ * t * l : P.leviGroup.zeroGroup) : P.leviSubgroup) * P.splitPartExp Y)⁻¹)) →
    ∀ (μ : Measure R.zeroGroup) (measures : OrbitalMeasureData μ γ)
      (μL : Measure P.leviGroup.zeroGroup) [μL.IsHaarMeasure]
      [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
      (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure] (c : ℝ≥0∞),
      measures.quotient = c • (μL.prod (μN.prod R.maximalCompactHaar)).map
        (fun p => leftQuotientMap (twistedCentralizer (MonoidHom.id R.zeroGroup) γ)
          (P.leviZeroInclusion p.1 * P.nilradicalCompactMul p.2)) →
      orbitalIntegralOn measures (fun g : R.zeroGroup => f g) = 0

end Langlands.RealReductive.ParabolicPair
