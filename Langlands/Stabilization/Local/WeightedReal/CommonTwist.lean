import Langlands.Stabilization.Local.WeightedReal.InductionEntire
import Langlands.Stabilization.Local.WeightedReal.TwistedInduction

/-! # A parameter-independent twisting operator on normalized induction -/

noncomputable section

open MeasureTheory Langlands.Archimedean Langlands.RealReductive Langlands.RealReductive.InducedTrace
open Langlands.Endoscopy Langlands.Endoscopy.Archimedean
open scoped CompactlySupported

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- Normalized induction with all exponents realized on the Hilbert space at zero. -/
def commonInduction
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,z} P.zeroLeviSubgroup) (ν : P.ComplexDual) :
    HilbertRepresentation.{v, max v z} G where
  Space := P.normalizedInductionSpace σ 0
  action := action P σ ν
  continuous_action := continuous_action P σ ν

/-- One base-point operator works for every compatible exponent. Its translates
and test integrals have entire extensions to the full exponent space. -/
def CommonTwistStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : Type w) [TopologicalSpace X] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,z} P.zeroLeviSubgroup) (B : TwistedSpace G X)
    (hB : B.IsTopological) (δ : X) (ω : G →* ℂ) (U : σ.Space ≃ₗᵢ[ℂ] σ.Space),
    UnitaryCharacter ω →
    (∃ ν, CompatibleInductionTwist P σ ν (B.continuousAd hB δ) ω U) →
    let H := P.normalizedInductionSpace σ 0
    ∃ T : H →L[ℂ] H, Isometry T ∧ IsUnit T ∧
      (∀ ν, CompatibleInductionTwist P σ ν (B.continuousAd hB δ) ω U →
        ∃ τ : TwistedAction B ω (commonInduction P σ ν), τ.op δ = T ∧
          (∀ γ, τ.op γ = (action P σ ν ((B.chart δ).symm γ)).comp T) ∧
          ∀ (f : C(R.maximalCompact, σ.Space)) (hf : P.IsCompactCovariant σ f),
            ∃ (f' : C(R.maximalCompact, σ.Space)) (hf' : P.IsCompactCovariant σ f'),
              T (P.compactPictureVector 0 hf) = P.compactPictureVector 0 hf' ∧
              ∀ g, P.compactExtension σ ν f' (B.ad δ g) =
                (ω g)⁻¹ • U (P.compactExtension σ ν f g)) ∧
      (∀ γ, AnalyticOnNhd ℂ (fun ν =>
        (action P σ ν ((B.chart δ).symm γ)).comp T) Set.univ) ∧
      ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
        (f : C_c(G, ℂ)), AnalyticOnNhd ℂ (fun ν =>
          (integratedCompactSupportAction (action P σ ν) (continuous_action P σ ν) μ f).comp T)
          Set.univ

end Langlands.Stabilization.Local.WeightedReal
