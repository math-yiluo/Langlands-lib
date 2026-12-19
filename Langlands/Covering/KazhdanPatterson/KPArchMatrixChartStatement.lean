import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth

/-! # Detecting smoothness through a locally injective linear representation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open scoped Manifold ContDiff _root_.Topology

/-- A continuous homomorphism into units of a finite-dimensional real algebra,
injective near the identity, detects smoothness of continuous maps into the
group. This allows a choice of Lie atlas on a finite cover of a matrix group. -/
def KPArchMatrixChartStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A]
    (q : G →* Aˣ), Continuous q → (∃ s ∈ 𝓝 (1 : G), Set.InjOn q s) →
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {M : Type} [TopologicalSpace M] [ChartedSpace F M] (f : M → G), Continuous f →
        (ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f ↔ ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ (q ∘ f))

end Langlands.KazhdanPatterson
