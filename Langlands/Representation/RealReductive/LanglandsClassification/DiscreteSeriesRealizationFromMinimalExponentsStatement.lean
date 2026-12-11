import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.LanglandsClassification.SplitCoinvariantSpectrum

/-! # Discrete-series realizations from strict ordinary minimal exponents -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Strict normalized ordinary minimal exponents give a discrete-series
Hilbert realization when the group equals its zero group. -/
def DiscreteSeriesRealizationFromMinimalExponentsStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType → R.zeroGroup = ⊤ →
  ∀ (X : GKModule.{u, v, w'} R), X.IsIrreducible → X.IsAdmissible →
  ∀ (L : ParabolicPair R), L.IsMinimal →
    (∀ ν ∈ X.splitCoinvariantExponents L, ∀ H ∈ L.closedPositiveChamber, H ≠ 0 → 0 < (ν H).re) →
    ∃ σ : HilbertRepresentation.{v, w} G,
      let V := σ.toFrechet
      let Y := GKModule.ofRepresentation V (harishChandraKAction R V) (harishChandraLieAction R V)
        (isHarishChandraModuleOf_harishChandra R V)
      R.IsIrreducibleDiscreteSeries σ ∧ X.IsEquivalent Y

end Langlands.RealReductive
