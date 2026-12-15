import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Basic

noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace Langlands.Analysis

/-- Finite-dimensionality in the radial coordinate turns bounds for
individual right translates into one bound uniform over compact sets. -/
def FiniteRadialSpanStatement : Prop :=
  ∀ (Q : Type) [TopologicalSpace Q] [MeasurableSpace Q] (ν : Measure Q) [IsFiniteMeasure ν]
    (R I G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (c : I → R → G → ℂ) (r : Q → R) (t : Q → G) (S : Set G),
    IsCompact S → (∀ x, t x ∈ S) → (∀ i a, Continuous (c i a)) →
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun p : I × G => fun a => c p.1 a p.2))) →
    (∀ i u, ∃ (f : Q → ℂ) (b : ℝ), Continuous f ∧ MemLp f 2 ν ∧
      ∀ x, ‖c i (r x) (t x * u)‖ ≤ b + ‖f x‖) →
    ∃ g : Q → ℝ, Continuous g ∧ Integrable (fun x => g x ^ 2) ν ∧ (∀ x, 1 ≤ g x) ∧
      ∀ (i : I) (T : Set G), IsCompact T → ∃ B : ℝ, 0 ≤ B ∧
        ∀ x, ∀ y ∈ T, ‖c i (r x) y‖ ≤ B * g x

end Langlands.Analysis
