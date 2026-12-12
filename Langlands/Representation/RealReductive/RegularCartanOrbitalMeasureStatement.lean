import Langlands.Representation.RealReductive.CartanLeviQuotientMeasure

/-! # The regular centralizer quotient in parabolic coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Langlands.TraceFormula
open scoped ENNReal

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v

/-- The measure on the centralizer quotient at a regular Cartan element is proportional
to the image of the product of Haar measures on the zero group of the full Levi, the
nilradical and the maximal compact subgroup. The split parameters also belong to the
split Lie algebra of the ambient zero group. -/
def RegularCartanOrbitalMeasureStatement {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  ∀ P : ParabolicPair R,
    (∀ y : P.splitPartSlice, y.val.toAdd ∈ P.splitZeroPart) ∧
    (R.IsInnerType → ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
      P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype →
      ∀ γ : R.zeroGroup, γ ∈ R.cartanSubgroup 𝔥 → R.IsRegular (γ : G) →
      ∀ μ : Measure R.zeroGroup, μ.IsHaarMeasure → ∀ measures : OrbitalMeasureData μ γ,
      ∀ μL : Measure P.leviGroup.zeroGroup, μL.IsHaarMeasure →
      ∀ [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
        (μN : Measure P.nilradicalSubgroup), μN.IsHaarMeasure →
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
        measures.quotient = c • (μL.prod (μN.prod R.maximalCompactHaar)).map
          (fun p => leftQuotientMap (twistedCentralizer (MonoidHom.id R.zeroGroup) γ)
            (P.leviZeroInclusion p.1 * P.nilradicalCompactMul p.2)))

end Langlands.RealReductive
