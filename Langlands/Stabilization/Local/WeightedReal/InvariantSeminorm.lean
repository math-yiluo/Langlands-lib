import Langlands.Stabilization.Local.WeightedReal.RealTestTopology
import Langlands.Geometry.Manifold.SmoothGroupListDerivative
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-! # Left-invariant derivative estimates for tests of fixed support -/

open Langlands.Analysis Langlands.Geometry.Manifold TopologicalSpace
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Sup norms of left-invariant derivatives are continuous seminorms on tests
supported in a fixed compact set. Every continuous seminorm on these tests is
bounded by a multiple of a finite sum of them. -/
def InvariantSeminormStatement : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type*) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] (K : Compacts G),
    letI := testTopology E G
    let U := testsOn E (K : Set G)
    let W := List (GroupLieAlgebra 𝓘(ℝ, E) G)
    ∃ p : W → Seminorm ℂ U,
      (∀ w, Continuous (p w) ∧ ∀ f : U, p w f =
        ‖(⟨fun x => listDirectionalDerivative w f.val.val x,
          (contMDiff_listDirectionalDerivative w f.val.property.1).continuous.comp
            continuous_subtype_val⟩ : C(K, ℂ))‖) ∧
      ∀ q : Seminorm ℂ U, Continuous q → ∃ (s : Finset W) (C : ℝ), 0 < C ∧
        ∀ f, q f ≤ C * ∑ w ∈ s, p w f

end Langlands.Stabilization.Local.WeightedReal
