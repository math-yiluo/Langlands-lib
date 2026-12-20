import Langlands.Representation.Archimedean.HarishChandraCharacterEigendistribution

/-! # Central eigenvalues for the archimedean restriction of an irreducible action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson
open Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold MeasureTheory
open scoped Manifold ContDiff _root_.InnerProductSpace

/-- When the image and its centralizer generate the full group, the
infinitesimal centre acts through scalars on the archimedean restriction
of a full-group irreducible unitary representation. -/
def KPArchCentralScalarStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G], IsHarishChandraClass (G := G) 𝓘(ℝ, E) →
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  haveI : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  let U := UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra 𝓘(ℝ, E) G)
  ∀ (A : Type) [Group A] (j : G →* A), (∀ x : A, ∃ a b, x = j a * b ∧ ∀ g, Commute b (j g)) →
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : A →* (V →L[ℂ] V)) (hc : IsContinuousRepresentation (ρ.comp j)),
    (∀ x v w, ⟪ρ x v, ρ x w⟫_ℂ = ⟪v,w⟫_ℂ) → IsTopologicallyIrreducible ρ →
  ∀ z : U, (∀ u, Commute z u) → ∃ c : ℂ,
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
    let L := integratedManifoldTestAction 𝓘(ℝ, E) (ρ.comp j) hc μ
    ∀ f, L (leftRegularTestEnvelopingAction 𝓘(ℝ, E) z f) = c • L f

end Langlands.KazhdanPatterson
