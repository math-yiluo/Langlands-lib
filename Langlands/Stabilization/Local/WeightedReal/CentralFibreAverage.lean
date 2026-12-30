import Langlands.Stabilization.Local.WeightedReal.StableFibreCutoff

/-! # A compact test for the central average on specified fibres -/

noncomputable section

open MeasureTheory Langlands.Analysis
open scoped Manifold ContDiff Pointwise

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Local realization of an average by a compact smooth test, preserving
proportionality on every fibre and the values of forms on the specified fibres. -/
def CentralFibreAverageStatement : Prop :=
  ∀ (X Y V : Type) [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [T2Space X] [SecondCountableTopology X] [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V X] [LieGroup 𝓘(ℝ, V) ∞ X]
    (N : Subgroup X) (j : Y → X), Continuous j →
    (∀ K : Set X, IsCompact K → IsCompact {c | ∃ n ∈ N, j c * n ∈ K}) →
    (∀ x K, IsCompact K → Disjoint (leftFibre N x) K → ∃ b, IsFibreCutoff V N x K b) →
    ∀ (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] (w : Y → ℂ), Continuous w →
    let T := ManifoldTestFunction 𝓘(ℝ, V) X
    ∀ (f : T) (L : Y → T), (∀ c y, (L c).val y = f.val (j c * y)) →
    ∀ K : Set X, IsCompact K →
    let S := (N : Set X) * K
    let g := fun y => ∫ c, w c * (L c).val y ∂ν
    ∃ u : T, Set.EqOn u.val g S ∧
      (∀ x, ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧ ∀ y ∈ leftFibre N x, u.val y = (r : ℂ) * g y) ∧
      ∀ F : T →ₗ[ℂ] ℂ, (letI := testTopology V X; Continuous F) →
        (∀ v v' : T, Set.EqOn v.val v'.val S → F v = F v') →
        F u = ∫ c, w c * F (L c) ∂ν

#check CentralFibreAverageStatement

end Langlands.Stabilization.Local.WeightedReal
