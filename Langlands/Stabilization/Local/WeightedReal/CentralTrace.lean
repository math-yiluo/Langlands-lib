import Langlands.Representation.RealReductive.HarishChandraTraceCentralCharacter

/-! # Infinitesimal characters of twisted weighted traces -/

noncomputable section

open Langlands.Algebra Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
  Langlands.RealReductive MeasureTheory
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A scalar infinitesimal character of a unitary admissible module passes to
smooth vectors, integration and twisted traces with a possibly unbounded weight. -/
def CentralTraceStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,w} G),
    π.IsUnitary → IsAdmissibleLC π.action R.maximalCompact →
    ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
      HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) χ →
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    letI := R.lieGroup (minSmoothness ℝ 3)
    letI := R.t2Space
    letI := R.secondCountableTopology
    let Test := ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G
    ∀ z : R.envelopingCenter,
      let Z := R.expChartEnvelopingEquiv z.val
      let L := leftRegularTestEnvelopingAction 𝓘(ℝ, R.lieAlgebra) (G := G) Z
      (∀ v : Archimedean.smoothVectors 𝓘(ℝ, R.lieAlgebra) π.action,
        (SmoothVectorManifold.envelopingAction 𝓘(ℝ, R.lieAlgebra) π.action Z v : π.Space) =
          χ z • (v : π.Space)) ∧
      ∀ (μ : Measure G) [μ.IsHaarMeasure],
        let A := integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) π.action π.continuous_action μ
        (∀ f, A (L f) = χ z • A f) ∧
        ∀ (T : π.Space →L[ℂ] π.Space) (D : Submodule ℂ π.Space) (W : D →ₗ[ℂ] π.Space)
          (Y : Test → π.Space →L[ℂ] π.Space),
          (∀ f, IsTraceClass (Y f) ∧ ∀ y, ∃ h : A f (T y) ∈ D, W ⟨A f (T y), h⟩ = Y f y) →
          ∀ f, Y (L f) = χ z • Y f ∧ operatorTrace (Y (L f)) = χ z * operatorTrace (Y f)

end Langlands.Stabilization.Local.WeightedReal
