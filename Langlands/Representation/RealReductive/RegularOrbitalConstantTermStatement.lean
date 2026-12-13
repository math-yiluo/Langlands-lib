import Langlands.Representation.RealReductive.CartanLeviQuotientMeasure
import Langlands.Representation.RealReductive.ConstantTerm

/-! # The constant term formula for nonnegative regular orbital integrals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory Langlands.TraceFormula
open scoped ENNReal

universe u v

/-- For a regular element in the zero group of a group of inner type, the orbital
integral of a nonnegative continuous function of compact support is a positive finite
multiple of the conjugation integral of the norm of the averaged constant term at
an elliptic regular Levi element, at a fixed split parameter. -/
def RegularOrbitalConstantTermStatement {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  R.IsInnerType → ∀ γ : R.zeroGroup, R.IsRegular (γ : G) →
  ∃ (P : ParabolicPair R) (t : P.leviGroup.zeroGroup) (Y : P.splitZeroPart),
    P.leviGroup.IsInnerType ∧ P.leviGroup.IsEllipticRegular (t : P.leviSubgroup) ∧
    ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure → ∀ measures : OrbitalMeasureData μ γ,
    ∀ (μL : Measure P.leviGroup.zeroGroup), μL.IsHaarMeasure →
    ∀ [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
      (μN : Measure P.nilradicalSubgroup), μN.IsHaarMeasure →
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      ∀ f : R.zeroGroup → ℝ, (∀ x, 0 ≤ f x) → Continuous f → HasCompactSupport f →
        ∫⁻ q, ‖twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ f q‖ₑ ∂measures.quotient =
          c * ∫⁻ m, ‖P.constantTerm μN (R.conjugationAverage (fun x => (f x : ℂ)))
            (P.leviZeroToSlice (m⁻¹ * t * m) * P.splitZeroExp Y)‖ₑ ∂μL

end Langlands.RealReductive
