import Langlands.Endoscopy.RationalPullback
import Langlands.TraceFormula.TwistedOrbital
import Langlands.TraceFormula.QuotientCharacterMultiplier

/-! # The rational pullback laws and the quotient operator

Mœglin–Waldspurger, vol. 2, X.5.1, pp. 1203–1204, and the comparison
with positive right translation and inverse pullback on the left quotient.
-/

noncomputable section

namespace Langlands.Endoscopy.RationalPullback

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

universe u

/-- Independence of the rational lift, two-sided covariance in `aθ` coordinates,
central-character transport and stability, and the ordinary right action. -/
def PointwiseStatement : Prop :=
  ∀ {G : Type u} [Group G] (Γ : Subgroup G) (θ : G ≃* G)
    (hθ : ∀ x : G, θ x ∈ Γ ↔ x ∈ Γ) (ω : G →* Circle) (hω : ∀ x ∈ Γ, ω x = 1)
    (d : Γ) (a : G),
    let T := action Γ θ hθ ω hω
    let R := rightAction Γ
    (∀ e : Γ, T d a = T e a) ∧
    (∀ (x y : G) (φ : Functions Γ),
      T d (x * a * θ y) φ = (ω y : ℂ) • R x (T d a (R y φ))) ∧
    (∀ (A : Subgroup G), A ≤ Subgroup.center G →
      ∀ (χ : A →* Circle) (φ : Functions Γ), TransformsBy Γ A χ φ →
        (∀ (z : A) (g : G), (T d a φ).val (θ z.val * g) =
          ((χ z * ω z.val : Circle) : ℂ) * (T d a φ).val g) ∧
        (∀ (hA : ∀ z : G, θ z ∈ A ↔ z ∈ A),
          (∀ z : A, χ ⟨θ z.val, (hA _).mpr z.property⟩ = χ z * ω z.val) →
            TransformsBy Γ A χ (T d a φ))) ∧
    action Γ (MulEquiv.refl G) (fun _ => Iff.rfl) 1 (fun _ _ => rfl) d a = R a

/-- Comparison on actual representatives of `L²` classes. The unweighted formula
only requires the stated measure preservation. The multiplier uses Borel structure
and a continuous character. -/
def L2ComparisonStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (θ : G ≃ₜ* G) (hθ : ∀ x : G, θ x ∈ Γ ↔ x ∈ Γ)
    [MeasurableSpace (LeftQuotient Γ)] (ν : Measure (LeftQuotient Γ))
    (hR : ∀ x : G, MeasurePreserving (rightTranslate Γ x) ν ν)
    (hI : MeasurePreserving (quotientAutomorphism Γ θ hθ).symm ν ν)
    (d : Γ) (a : G) (φ : Functions Γ) (v : Lp ℂ 2 ν),
    onQuotient Γ φ =ᵐ[ν] (v : LeftQuotient Γ → ℂ) →
    let R := quotientRightRegular Γ ν hR
    let I := twistOperator Γ θ hθ ν hI
    (onQuotient Γ (action Γ θ.toMulEquiv hθ 1 (fun _ _ => rfl) d a φ) =ᵐ[ν]
      (R a (I v) : LeftQuotient Γ → ℂ)) ∧
    (∀ [BorelSpace (LeftQuotient Γ)] (ω : G →* Circle) (hω : ∀ x ∈ Γ, ω x = 1)
      (hc : Continuous ω),
      onQuotient Γ (action Γ θ.toMulEquiv hθ ω hω d a φ) =ᵐ[ν]
        (R a (I (quotientCharacterMultiplier Γ ω hω ν hc v)) : LeftQuotient Γ → ℂ))

/-- The pointwise laws together with their `L²` comparison. -/
def RationalPullbackStatement : Prop :=
  PointwiseStatement.{u} ∧ L2ComparisonStatement.{u}

end Langlands.Endoscopy.RationalPullback
