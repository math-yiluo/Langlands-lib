import Langlands.Endoscopy.Archimedean.OmegaRepresentation
import Langlands.Representation.RealReductive.GlobalCharacterStatement
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.Induction
import Langlands.Analysis.ManifoldTestDistribution

/-! # Distribution characters of Hilbert space omega-representations -/

noncomputable section
open Langlands.RealReductive Langlands.Analysis MeasureTheory
open scoped Manifold

namespace Langlands.Endoscopy.Archimedean

universe u v w d

namespace OmegaRepresentation

open scoped ContDiff

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
  {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G]

/-- A functional on twisted tests is a distribution if in every torsor chart
it is given by a distribution on the real group. -/
def IsTestDistribution (R : RealReductiveGroup 𝔸 G) (B : TwistedSpace G X)
    (D : tests R B →ₗ[ℂ] ℂ) : Prop :=
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let := R.t2Space
  let := R.secondCountableTopology
  ∀ δ : X, ∃ d : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G →ₗ[ℂ] ℂ,
    ManifoldTestFunction.IsDistribution d ∧
    ∀ f : tests R B, D f = d ⟨fun g => f.val (B.left g δ), f.property δ⟩

end OmegaRepresentation

/-- A linear compact-type multiplicity bound gives a unique character on
smooth compactly supported tests, independent of the torsor chart. -/
def OmegaCharacterStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
    (π : OmegaRepresentation.{u,v,w} B ω) (C : ℝ),
    HasKTypeMultiplicityBound R π.ordinary C →
    ∃! D : OmegaRepresentation.tests R B →ₗ[ℂ] ℂ,
      (∀ δ, ∀ f : OmegaRepresentation.tests R B, π.HasTrace δ μ f.val (D f)) ∧
      OmegaRepresentation.IsTestDistribution R B D ∧
      ∀ (g : G) (f : OmegaRepresentation.tests R B), ∃ f' : OmegaRepresentation.tests R B,
        (∀ γ, f'.val γ = f.val (B.conj g γ)) ∧ D f' = ω g⁻¹ * D f

end Langlands.Endoscopy.Archimedean
