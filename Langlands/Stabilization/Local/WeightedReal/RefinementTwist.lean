import Langlands.Stabilization.Local.WeightedReal.TwistedInduction
import Langlands.Representation.RealReductive.ParabolicRefinementEquivalence
import Langlands.Representation.Archimedean.HarishChandraIntegratedSmoothVectors

/-! # The base-point operator and induction in stages -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Archimedean Langlands.RealReductive
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

/-- Action on compact-picture vectors by the twisted section formula,
with `U` the operator on the inducing space. -/
def TransformsSections
    {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    (σ : HilbertRepresentation P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (θ : G ≃ₜ* G) (χ : G →* ℂ) (U : σ.Space →L[ℂ] σ.Space)
    (T : P.normalizedInductionSpace σ ν →L[ℂ] P.normalizedInductionSpace σ ν) : Prop :=
  ∀ (f : C(R.maximalCompact, σ.Space)) (hf : P.IsCompactCovariant σ f),
    ∃ (f' : C(R.maximalCompact, σ.Space)) (hf' : P.IsCompactCovariant σ f'),
      T (P.compactPictureVector ν hf) = P.compactPictureVector ν hf' ∧
      ∀ g, P.compactExtension σ ν f' (θ g) = (χ g)⁻¹ • U (P.compactExtension σ ν f g)

/-- For the refinement of `P` by `Q`, the compact section formula transports
under the canonical isometry. In particular it intertwines the base-point
operators and hence the integrated twisted actions on full smooth tests. -/
def RefinementTwistStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)
    (σ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup) (νQ : Q.ComplexDual) (νP : P.ComplexDual)
    (θ : G ≃ₜ* G) (θ₀ : P.zeroLeviSubgroup ≃ₜ* P.zeroLeviSubgroup) (χ : G →* ℂ),
    (∀ m, (θ₀ m : G) = θ (m : G)) →
    let τ := Q.normalizedInduction σ νQ
    let P' := P.refinement Q
    let σ' := P.refinementCoefficient Q σ
    let ν' := P.parabolicRefinementParameter Q νQ νP
    let π := P'.normalizedInduction σ' ν'
    let ρ := P.normalizedInduction τ νP
    let e := P.refinementEquivalence Q σ νQ νP
    ∀ (U : σ.Space →L[ℂ] σ.Space) (V : τ.Space →L[ℂ] τ.Space) (T : π.Space →L[ℂ] π.Space),
      TransformsSections Q σ νQ θ₀ (χ.comp P.zeroLeviSubgroup.subtype) U V →
      TransformsSections P' σ' ν' θ χ U T →
      (∀ (f : C(R.maximalCompact, σ.Space)) (hf : P'.IsCompactCovariant σ' f),
        let v := P'.compactPictureVector ν' hf
        ∃ (l r : C(R.maximalCompact, τ.Space)) (hl : P.IsCompactCovariant τ l)
          (hr : P.IsCompactCovariant τ r),
          e v = P.compactPictureVector νP hl ∧ e (T v) = P.compactPictureVector νP hr ∧
          ∀ g, P.compactExtension τ νP r (θ g) = (χ g)⁻¹ • V (P.compactExtension τ νP l g)) ∧
      ∀ D : ρ.Space →L[ℂ] ρ.Space, TransformsSections P τ νP θ χ V D →
        (∀ v, e (T v) = D (e v)) ∧
        ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
          letI := moduleNormedRing 𝔸
          letI := moduleNormedAlgebra 𝔸
          letI := R.expChartedSpace
          ∀ (f : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G) v,
            e (integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) π.action π.continuous_action μ f (T v)) =
              integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) ρ.action ρ.continuous_action μ f (D (e v))

end Langlands.Stabilization.Local.WeightedReal
