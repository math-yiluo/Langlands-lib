import Langlands.Endoscopy.Archimedean.OmegaRepresentation
import Langlands.Representation.RealReductive.InductionContinuousVectors

/-! # Twisting the normalized induced action -/

noncomputable section

open Langlands.Endoscopy Langlands.Endoscopy.Archimedean Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

section Action

variable {G : Type*} [Group G] [TopologicalSpace G] {X : Type*}

/-- Twisted operators on a specified ordinary Hilbert representation. -/
structure TwistedAction (B : TwistedSpace G X) (ω : G →* ℂ) (π : HilbertRepresentation G) where
  op : X → (π.Space →L[ℂ] π.Space)
  invertible : ∀ γ, IsUnit (op γ)
  left : ∀ g γ x, op (B.left g γ) x = π.action g (op γ x)
  right : ∀ γ g x, op (B.right γ g) x = ω g • op γ (π.action g x)

/-- Package the action with its ordinary representation. -/
def TwistedAction.toOmega {B : TwistedSpace G X} {ω : G →* ℂ} {π : HilbertRepresentation G}
    (a : TwistedAction B ω π) : OmegaRepresentation B ω :=
  ⟨π, a.op, a.invertible, a.left, a.right⟩

end Action

/-- The base point preserves the compact and parabolic subgroups. Its
coefficient operator intertwines the full normalized inducing action,
including the split exponent and the half modulus. -/
structure CompatibleInductionTwist
    {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    (σ : HilbertRepresentation P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (θ : G ≃ₜ* G) (ω : G →* ℂ) (U : σ.Space ≃ₗᵢ[ℂ] σ.Space) : Prop where
  compact : ∀ g, θ g ∈ R.maximalCompact ↔ g ∈ R.maximalCompact
  parabolic : ∀ g, θ g ∈ P.inducingSubgroup ↔ g ∈ P.inducingSubgroup
  intertwines : ∀ s t : P.inducingSubgroup, θ s = (t : G) → ∀ x,
    P.inducingRep σ ν t (U x) = ω s • U (P.inducingRep σ ν s x)

/-- Twisted action on normalized induction, with its formula on the
continuous compact picture extended back to the group. -/
def TwistedInductionStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : Type w) [TopologicalSpace X] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,z} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (B : TwistedSpace G X) (hB : B.IsTopological) (δ : X)
    (ω : G →* ℂ) (U : σ.Space ≃ₗᵢ[ℂ] σ.Space),
    UnitaryCharacter ω → CompatibleInductionTwist P σ ν (B.continuousAd hB δ) ω U →
    ∃ a : TwistedAction B ω (P.normalizedInduction σ ν),
      Isometry (a.op δ) ∧
      ∀ (f : C(R.maximalCompact, σ.Space)) (hf : P.IsCompactCovariant σ f),
        ∃ (f' : C(R.maximalCompact, σ.Space)) (hf' : P.IsCompactCovariant σ f'),
          a.op δ (P.compactPictureVector ν hf) = P.compactPictureVector ν hf' ∧
          ∀ g, P.compactExtension σ ν f' (B.ad δ g) =
            (ω g)⁻¹ • U (P.compactExtension σ ν f g)

end Langlands.Stabilization.Local.WeightedReal
