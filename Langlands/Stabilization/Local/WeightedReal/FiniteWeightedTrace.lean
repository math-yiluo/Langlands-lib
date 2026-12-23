import Langlands.Stabilization.Local.WeightedReal.CompactFiniteTests
import Langlands.Endoscopy.Archimedean.OmegaRepresentation
import Langlands.Representation.Archimedean.HarishChandraIntegratedSmoothVectors
import Langlands.Representation.RealReductive.BiKFiniteTrace

/-! # Weighted traces on compact-finite tests in a twisted group chart -/

noncomputable section

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.Endoscopy Langlands.Endoscopy.Archimedean Langlands.RealReductive
open MeasureTheory
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

/-- A weight on the algebraic space `F` can act after `U` when `U` takes
values in `F`. Record the trace of the resulting Hilbert space operator. -/
def HasFiniteWeightedTrace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (F : Submodule ℂ V) (W : F →ₗ[ℂ] V) (U : V →L[ℂ] V) (c : ℂ) : Prop :=
  ∃ L : V →L[ℂ] V, FiniteDimensional ℂ L.toLinearMap.range ∧ IsTraceClass L ∧
    operatorTrace L = c ∧ ∀ x, ∃ hx : U x ∈ F, L x = W ⟨U x, hx⟩

/-- Finite-rank twisted integration and the trace with an arbitrary weight
on the compact-finite vectors. The action on tests uses the chart `g ↦ gδ`. -/
def FiniteWeightedTraceStatement
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type u) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    (X : Type v) : Prop :=
  ∀ (B : TwistedSpace G X) (χ : G →* ℂ) (π : OmegaRepresentation.{u,v,w} B χ)
    (δ : X) (μ : Measure G) [μ.IsHaarMeasure] (K : Subgroup G),
    IsAdmissibleLC π.ordinary.action K →
    let T := compactFiniteTests E (fun (k : K) (g : G) => (k : G)⁻¹ * g)
    let F : Submodule ℂ π.ordinary.Space := kFiniteVectors π.ordinary.toFrechet.linearRepresentation K
    let U := fun f : T => (integratedManifoldTestAction 𝓘(ℝ, E) π.ordinary.action
      π.ordinary.continuous_action μ f.val).comp (π.op δ)
    (∀ f : T, FiniteDimensional ℂ (U f).toLinearMap.range ∧ ∀ x, U f x ∈ F) ∧
    ∀ W : F →ₗ[ℂ] π.ordinary.Space, ∃! J : T →ₗ[ℂ] ℂ,
      (∀ f, HasFiniteWeightedTrace F W (U f) (J f)) ∧
      (W = F.subtype → ∀ (φ : X → ℂ) (f : T), (∀ g, φ (B.left g δ) = f.val.val g) →
        π.HasTrace δ μ φ (J f))

end Langlands.Stabilization.Local.WeightedReal
