import Langlands.Stabilization.Local.WeightedReal.FiniteWeightedTrace
import Langlands.Representation.RealReductive.GlobalCharacterTraceClass

/-! # Smooth twisted traces for closed weights -/

noncomputable section

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.Endoscopy Langlands.Endoscopy.Archimedean Langlands.RealReductive
open MeasureTheory
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

/-- Closedness uses the ambient Hilbert space on both sides of the graph. -/
def IsClosedWeight {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (D : Submodule ℂ V) (W : D →ₗ[ℂ] V) : Prop :=
  IsClosed (Set.range fun x : D => (x.val, W x))

/-- A closed weight defined on the smooth and compact-finite vectors gives
a trace class operator on each smooth test and a continuous distribution
uniquely determined by its finite weighted traces. -/
def SmoothWeightedTraceStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w) : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (B : TwistedSpace G X) (χ : G →* ℂ)
    (π : OmegaRepresentation.{v,w,z} B χ) (δ : X) (μ : Measure G) [μ.IsHaarMeasure],
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    letI : T2Space G := R.isEmbedding.t2Space
    letI := R.secondCountableTopology
    letI := testTopology R.lieAlgebra G
    let K := R.maximalCompact
    let F : Submodule ℂ π.ordinary.Space := kFiniteVectors π.ordinary.toFrechet.linearRepresentation K
    let I := integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) π.ordinary.action
      π.ordinary.continuous_action μ
    let T := compactFiniteTests R.lieAlgebra (fun (k : K) (g : G) => (k : G)⁻¹ * g)
    IsAdmissibleLC π.ordinary.action K →
    (∃ C : ℝ, HasKTypeMultiplicityBound R π.ordinary C) →
    ∀ (D : Submodule ℂ π.ordinary.Space) (W : D →ₗ[ℂ] π.ordinary.Space) (hF : F ≤ D),
      Langlands.Archimedean.smoothVectors 𝓘(ℝ, R.lieAlgebra) π.ordinary.action ≤ D →
      IsClosedWeight D W →
      ∃ (A : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G →ₗ[ℂ]
            (π.ordinary.Space →L[ℂ] π.ordinary.Space))
        (J : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G →ₗ[ℂ] ℂ),
        Continuous A ∧ Continuous J ∧
        (∀ f x, ∃ hx : I f (π.op δ x) ∈ D, A f x = W ⟨I f (π.op δ x), hx⟩) ∧
        (∀ f, IsTraceClass (A f) ∧ J f = operatorTrace (A f)) ∧
        (∀ f : T, HasFiniteWeightedTrace F (W.comp (Submodule.inclusion hF))
          ((I f.val).comp (π.op δ)) (J f.val)) ∧
        ∀ J' : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G →ₗ[ℂ] ℂ, Continuous J' →
          (∀ f : T, J' f.val = J f.val) → J' = J

end Langlands.Stabilization.Local.WeightedReal
