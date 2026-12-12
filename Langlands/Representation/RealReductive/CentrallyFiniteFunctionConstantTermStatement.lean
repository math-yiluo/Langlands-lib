import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.ParabolicFamilyConstantTermStatement

/-! # Vanishing of constant terms under order-zero decay -/

set_option autoImplicit false

open MeasureTheory

namespace Langlands.RealReductive.ParabolicPair

open RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A smooth center-finite function with rapid spherical decay on the zero group has
vanishing constant terms along parabolics with nontrivial split zero part, assuming
the spherical function estimate. -/
def CentrallyFiniteFunctionConstantTermStatement (P : ParabolicPair R) : Prop :=
  ConstantTermXiEstimateStatement.{u,v} → R.IsInnerType →
  ∀ (d : R.IwasawaCoordinates) [MeasurableSpace P.nilradicalSubgroup]
    [BorelSpace P.nilradicalSubgroup] (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure]
    (f : G → ℂ), IsEnvelopingCenterFiniteFunction R f →
    RapidXiDecay d (fun g : R.zeroGroup => f g) →
    ∀ H : P.splitZeroPart, H ≠ 0 → ∀ (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart),
      Integrable (fun n => f (P.nilradicalTranslate m Y n)) μN ∧
      ∫ n, f (P.nilradicalTranslate m Y n) ∂μN = 0

end Langlands.RealReductive.ParabolicPair
