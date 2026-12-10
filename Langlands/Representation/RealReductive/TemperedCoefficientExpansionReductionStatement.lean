import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.Tempered

/-! # Reduction of tempered coefficient asymptotics -/

set_option autoImplicit false

open Langlands.Archimedean MeasureTheory
open scoped InnerProductSpace

namespace Langlands.RealReductive

universe u v w

/-- Scalar coefficient asymptotics imply the chamber and standard face expansions
for compact-finite coefficients of irreducible unitary tempered representations.
The normalized exponents have nonpositive real part on the closed chamber. -/
def TemperedCoefficientExpansionReductionStatement : Prop :=
  CoefficientAsymptoticsStatement.{u, v} →
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (P₀ : ParabolicPair R), P₀.IsMinimal →
    ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
      (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (π : HilbertRepresentation.{v, w} G),
      π.IsIrreducible → π.IsUnitary → IsTempered R π μ →
      ∀ x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact,
        ∀ y ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact,
          let f : G → ℂ := fun g => ⟪x, π.action g y⟫_ℂ
          ∃ E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact),
            E₀.IsChamberExpansion f ∧ E₀.HasFiniteLeadingExponents ∧ E₀.GrowthCriterion f ∧
              (∀ ν ∈ E₀.exponents, ∀ H ∈ P₀.closedPositiveChamber, (ν H).re ≤ 0) ∧
              ∀ (P : ParabolicPair R) (h : P₀.StandardFace P),
                ∃ E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact),
                  E.IsFaceExpansion f ∧ E.HasFiniteLeadingExponents ∧ E.IsRegrouping h E₀

end Langlands.RealReductive
