import Langlands.Endoscopy.Archimedean.CompactOrbits
import Langlands.Endoscopy.Archimedean.CompactInterpolation

/-! # A right type bound for twisted invariant values -/

noncomputable section

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

open FiniteVectors

universe u v w

/-- Stability of the test space under translations by the maximal compact. -/
def Tests.TranslationStable (A : Tests) : Prop :=
  ∀ k : A.K, ∀ f : A.test, A.left k f.val ∈ A.test ∧ A.right k f.val ∈ A.test

/-- Simultaneous covariance under pullback by `γ ↦ k⁻¹ γ k`. -/
def Tests.Covariant (A : Tests) (χ : A.K →* ℂ) {Y : Type*}
    (Φ : A.test →ₗ[ℂ] (Y → ℂ)) : Prop :=
  ∀ (k : A.K) (f g : A.test), g.val = A.left k (A.right k f.val) → Φ g = χ k • Φ f

/-- For a right finite test, one may bound the right types in terms of the
left ones while preserving every coordinate of a covariant transform. -/
def RightTypesStatement : Prop :=
  ∀ (A : Tests.{u,v}), A.TranslationStable →
    ∀ (χ : A.K →* ℂ) (Ω : Finset A.Types), ∃ Λ : Finset A.Types,
    ∀ {Y : Type w} (Φ : A.test →ₗ[ℂ] (Y → ℂ)), A.Covariant χ Φ →
    ∀ f : A.test, f.val ∈ A.leftPart Ω → IsFiniteVector A.right f.val →
      ∃ g : A.test, g.val ∈ A.leftPart Ω ∧ g.val ∈ A.rightPart Λ ∧ Φ g = Φ f

end Langlands.Endoscopy.Archimedean.CompactTransfer
