import Langlands.Stabilization.Local.WeightedReal.CentralTrace
import Langlands.Stabilization.Local.WeightedReal.SmoothWeightedTrace
import Langlands.Stabilization.Local.WeightedReal.MultiplicityTrace

/-! # Sobolev control on finite vectors and twisted traces -/

noncomputable section

open Langlands.Algebra Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
  Langlands.RealReductive MeasureTheory
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A single enveloping operator dominates the weight on the smooth vectors
whose maximal compact orbit spans a finite-dimensional space. -/
def FiniteSobolevBound
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,w} G)
    (D : Submodule ℂ π.Space) (W : D →ₗ[ℂ] π.Space)
    (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (M : ℝ) : Prop :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  letI := R.expChartedSpace
  letI := R.lieGroup ∞
  letI := R.lieGroup (minSmoothness ℝ 3)
  let I := 𝓘(ℝ, R.lieAlgebra)
  let Z := SmoothVectorManifold.envelopingAction I π.action (R.expChartEnvelopingEquiv z)
  ∀ x : Archimedean.smoothVectors I π.action,
    x.val ∈ kFiniteVectors π.toFrechet.linearRepresentation R.maximalCompact →
    ∃ h : x.val ∈ D, ‖W ⟨x.val, h⟩‖ ≤ M * ‖(Z x).val‖

/-- Closed weights with a finite-vector Sobolev bound factor on the smooth
vectors and give a uniform twisted trace estimate. -/
def SobolevWeightStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra),
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    letI := R.lieGroup (minSmoothness ℝ 3)
    letI := R.t2Space
    letI := R.secondCountableTopology
    let I := 𝓘(ℝ, R.lieAlgebra)
    let Z := R.expChartEnvelopingEquiv z
    (∀ (π : HilbertRepresentation.{v,w} G) (D : Submodule ℂ π.Space) (W : D →ₗ[ℂ] π.Space)
        (M : ℝ), 0 ≤ M → IsClosedWeight D W → FiniteSobolevBound R π D W z M →
      ∃ B : π.Space →L[ℂ] π.Space, ‖B‖ ≤ M ∧
        ∀ x : Archimedean.smoothVectors I π.action, ∃ h : x.val ∈ D,
          W ⟨x.val, h⟩ = B (SmoothVectorManifold.envelopingAction I π.action Z x).val) ∧
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (f : ManifoldTestFunction I G),
      ∃ b : ℝ, 0 ≤ b ∧ ∀ (π : HilbertRepresentation.{v,w} G) (C M : ℝ),
        π.IsUnitary → HasKTypeMultiplicityBound R π C → 0 ≤ M →
        ∀ (D : Submodule ℂ π.Space) (W : D →ₗ[ℂ] π.Space),
          IsClosedWeight D W → FiniteSobolevBound R π D W z M →
        ∀ T : π.Space →L[ℂ] π.Space,
          let A := integratedManifoldTestAction I π.action π.continuous_action μ f
          ∃ Y : π.Space →L[ℂ] π.Space, (∀ y, ∃ h : A (T y) ∈ D, W ⟨A (T y), h⟩ = Y y) ∧
            IsTraceClass Y ∧ ‖operatorTrace Y‖ ≤ ‖T‖ * M * max C 0 * b

end Langlands.Stabilization.Local.WeightedReal
