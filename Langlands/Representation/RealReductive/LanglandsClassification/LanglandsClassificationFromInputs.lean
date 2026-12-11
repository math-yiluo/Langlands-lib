import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsDisjointnessFromInputs
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsExhaustionFromCoinvariants

/-! # Langlands classification from induction and coinvariant inputs -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Langlands decomposition, the basic induction and opposite-intertwining inputs,
the closed-chamber growth bound, and the extremal coinvariant input imply the
three assertions of the classification. -/
def LanglandsClassificationFromInputsStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  LanglandsDecompositionStatement.{u, v} →
  InductionBasicStatement.{u, v, w} →
  TemperedOppositeIntertwiningStatement.{u, v, w} R →
  TemperedOppositeCoefficientLimitStatement.{u, v, w} R →
  InducedClosedChamberGrowthStatement.{u, v, w} R →
  ExtremalParabolicCoinvariantStatement.{u, v, w} R →
  LanglandsClassificationStatement.{u, v, w} R

theorem langlandsClassificationFromInputs :
    LanglandsClassificationFromInputsStatement.{u, v, w} R := by
  intro hDecomposition hBasic hIntegral hLimit hGrowth hExtremal
  refine ⟨?_, langlandsDisjointnessFromInputs hDecomposition hBasic hIntegral hLimit hGrowth,
    langlandsExhaustionFromCoinvariants hBasic hIntegral hLimit hExtremal⟩
  intro hR P σ ν hData
  obtain ⟨j, hj⟩ := langlandsQuotientUniqueFromInputs hBasic hIntegral hLimit hR P σ ν hData
  let V := (P.normalizedInduction σ ν).toFrechet
  let V' := (P.opposite.normalizedInduction σ ν).toFrechet
  exact ⟨_, _, isHarishChandraModuleOf_harishChandra R V,
    _, _, isHarishChandraModuleOf_harishChandra R V', j, hj⟩

end Langlands.RealReductive
