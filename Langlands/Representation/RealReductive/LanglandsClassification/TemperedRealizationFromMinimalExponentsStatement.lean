import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.LanglandsClassification.SplitCoinvariantSpectrum
import Langlands.Representation.RealReductive.Tempered

/-! # Tempered Hilbert realizations from ordinary minimal exponents -/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace Langlands.RealReductive

open Langlands.Archimedean

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Nonnegative normalized ordinary minimal exponents yield an irreducible
tempered Hilbert realization of the Harish-Chandra module. -/
def TemperedRealizationFromMinimalExponentsStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType →
  ∀ (X : GKModule.{u, v, w'} R), X.IsIrreducible → X.IsAdmissible →
  ∀ (L : ParabolicPair R), L.IsMinimal →
    (∀ ν ∈ X.splitCoinvariantExponents L, ∀ H ∈ L.closedPositiveChamber, 0 ≤ (ν H).re) →
    ∃ σ : HilbertRepresentation.{v, w} G,
      let V := σ.toFrechet
      let Y := GKModule.ofRepresentation V (harishChandraKAction R V) (harishChandraLieAction R V)
        (isHarishChandraModuleOf_harishChandra R V)
      σ.IsIrreducible ∧ X.IsEquivalent Y ∧
        (letI : MeasurableSpace R.zeroGroup := borel _
         letI : BorelSpace R.zeroGroup := ⟨rfl⟩
         ∃ μ : Measure R.zeroGroup, μ.IsHaarMeasure ∧ IsTempered R σ μ)

end Langlands.RealReductive
