import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-! # Comparison of twisted traces on finite-length Harish-Chandra modules -/

open MeasureTheory Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Two compactly supported tests of finite left translation span have the same twisted
trace on all admissible finite-length Hilbert representations if their twisted traces
agree on the representations with irreducible Harish-Chandra module. The involution
preserves the maximal compact subgroup and acts on exponentials through its differential. -/
def TwistedTraceFiniteLengthStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (θ : G →* G) (θK : R.maximalCompact →* R.maximalCompact)
    (D₀ : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra)
    (D : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra),
    Function.Involutive θ → (∀ k : R.maximalCompact, (θK k : G) = θ k) →
    (∀ X : R.lieAlgebra, θ (R.exp X) = R.exp (D₀ X)) →
    (∀ X : R.lieAlgebra, D ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] D₀ X) →
    ∀ (H₁ H₂ : Subgroup G), R.maximalCompact ≤ H₁ → R.maximalCompact ≤ H₂ →
    ∀ [MeasurableSpace H₁] [BorelSpace H₁] [MeasurableSpace H₂] [BorelSpace H₂]
      (μ₁ : Measure H₁) (μ₂ : Measure H₂)
      [μ₁.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ₁]
      [μ₂.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ₂] (f₁ f₂ : G → ℂ),
    Continuous (fun h : H₁ => f₁ h) → HasCompactSupport (fun h : H₁ => f₁ h) →
    (Submodule.span ℂ
      (Set.range fun k : R.maximalCompact => fun h : H₁ => f₁ ((k : G)⁻¹ * h))).FG →
    Continuous (fun h : H₂ => f₂ h) → HasCompactSupport (fun h : H₂ => f₂ h) →
    (Submodule.span ℂ
      (Set.range fun k : R.maximalCompact => fun h : H₂ => f₂ ((k : G)⁻¹ * h))).FG →
    let M (V : HilbertRepresentation.{v, w} G) : GKModule.{u, v, w} R :=
      GKModule.ofRepresentation V.toFrechet (harishChandraKAction R _) (harishChandraLieAction R _)
        (isHarishChandraModuleOf_harishChandra R _)
    let Twists (V : HilbertRepresentation.{v, w} G) (I : V.Space →L[ℂ] V.Space) : Prop :=
      (∀ g x, I (V.action g x) = V.action (θ g) (I x)) ∧ Function.Involutive I
    let CommonTrace (V : HilbertRepresentation.{v, w} G) (I : V.Space →L[ℂ] V.Space) : Prop :=
      ∃ c : ℂ, HasTwistedTraceOn V.action H₁ μ₁ f₁ I c ∧
        HasTwistedTraceOn V.action H₂ μ₂ f₂ I c
    (∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      (M V).IsIrreducible → (M V).HasFiniteLength →
      ∀ (I : V.Space →L[ℂ] V.Space), Twists V I →
      ∀ (IK : Module.End ℂ (harishChandraSpace R V.toFrechet)), (∀ x, (IK x).val = I x.val) →
        CommonTrace V I) →
    ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      (M V).HasFiniteLength →
      ∀ (I : V.Space →L[ℂ] V.Space), Twists V I → CommonTrace V I

end Langlands.RealReductive
