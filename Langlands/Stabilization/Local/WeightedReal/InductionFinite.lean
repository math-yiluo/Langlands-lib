import Langlands.Stabilization.Local.WeightedReal.InductionEntire
import Langlands.Stabilization.Local.WeightedReal.WeightedDecay
import Langlands.Stabilization.Local.WeightedReal.FiniteWeightedTrace

/-! # Common finite-dimensional ranges and continuity of twisted weighted traces -/

noncomputable section

open MeasureTheory Langlands.Archimedean Langlands.RealReductive Langlands.LinearLieGroup
open Langlands.RealReductive.InducedTrace
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w r

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- A fixed left compact-finite test gives a common finite-dimensional range bound
at all complex parameters. For a continuous parameter family, pointwise continuity
of the twist after the weight on finite vectors suffices for trace continuity. -/
def InductionFiniteStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (A : Type r) [TopologicalSpace A] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (μ : Measure G) [μ.IsHaarMeasure],
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    letI := R.t2Space
    letI := R.secondCountableTopology
    let K := R.maximalCompact
    let π := P.normalizedInduction σ 0
    let F : Submodule ℂ π.Space := kFiniteVectors π.toFrechet.linearRepresentation K
    let L := compactFiniteTests R.lieAlgebra (fun (k : K) (g : G) => (k : G)⁻¹ * g)
    let I := fun ν => integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra)
      (action P σ ν) (continuous_action P σ ν) μ
    IsAdmissibleLC π.action K → ∀ f : L,
    (∃ S : Submodule ℂ π.Space, FiniteDimensional ℂ S ∧ S ≤ F ∧
      ∀ ν x, I ν f.val x ∈ S) ∧
    ∀ (ν : A → P.ComplexDual), Continuous ν →
    ∀ (B : A → π.Space →L[ℂ] π.Space) (D : A → Submodule ℂ π.Space)
      (W : ∀ a, D a →ₗ[ℂ] π.Space) (hD : ∀ a, F ≤ D a),
      (∀ x : F, Continuous (fun a => B a (W a ⟨x.val, hD a x.property⟩))) →
    ∃ j : A → ℂ, Continuous j ∧ ∀ a,
      IsWeightedTraceValue (D a) (W a) ((I (ν a) f.val).comp (B a)) (j a)

end Langlands.Stabilization.Local.WeightedReal
