import Langlands.Analysis.OperatorTraceOrthogonalCompression
import Langlands.Representation.RealReductive.IntegratedOperator

/-! # Additivity of integrated twisted traces -/

open Langlands.Analysis.OperatorIdeals MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

/-- The integrated twisted trace is additive along a closed invariant subspace.
The quotient is realized on the orthogonal complement by compression. -/
def TwistedTraceAdditivityStatement : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) (f : G → ℂ) (π : G →* (V →L[ℂ] V)) (B : V →L[ℂ] V)
    (S : Submodule ℂ V) [CompleteSpace S],
    (∀ g (x : S), π g (x : V) ∈ S) →
    (∀ x : S, B (x : V) ∈ S) →
    ∀ (πS : G →* (S →L[ℂ] S)) (πQ : G →* (Sᗮ →L[ℂ] Sᗮ)),
      (∀ g, πS g = orthogonalCompression S (π g)) →
      (∀ g, πQ g = orthogonalCompression Sᗮ (π g)) →
      ∀ c : ℂ, HasTwistedTraceOn π H μ f B c →
        ∃ a b : ℂ,
          HasTwistedTraceOn πS H μ f (orthogonalCompression S B) a ∧
          HasTwistedTraceOn πQ H μ f (orthogonalCompression Sᗮ B) b ∧ c = a + b

end Langlands.RealReductive
