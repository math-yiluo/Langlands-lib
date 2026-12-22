import Langlands.Endoscopy.MW.KStable
import Langlands.Endoscopy.MW.Parabolic

/-! # Twisted spaces with a rational origin -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Rational points of the algebraic center fixed by the twist. -/
def FixedCentral (θ : G ≅ G) (z : rationalPoints G) : Prop :=
  (∀ T, G.constantPoint z T ∈ Subgroup.center (T ⟶ G.X)) ∧ rationalPoints.mapEquiv θ z = z

/-- All points of a twisted space with a chosen rational origin are written in
left coordinates. The map from the chart at `b` to that at `1` is `p ↦ p * b`. -/
def PointedSpaceStatement : Prop :=
  ∀ {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (θ : G ≅ G) (b : rationalPoints G),
    let β := adjointAt θ b
    IsSpaceChart θ β (𝟙 G) b (fun _ => Set.univ) ∧
    (rationalTwist θ).ad b = rationalPoints.mapEquiv β ∧
    (FiniteGeometricOuterOrder β ↔ FiniteGeometricOuterOrder θ) ∧
    (∀ z, FixedCentral β z ↔ FixedCentral θ z) ∧
    (∀ p q : rationalPoints G,
      (rationalTwist θ).conj p q = twistedAction θ p⁻¹ q ∧
      adjointAt β p = adjointAt θ (p * b) ∧
      (TwistedSemisimple β p ↔ TwistedSemisimple θ (p * b)) ∧
      (Nonempty (RegularModel β p) ↔ Nonempty (RegularModel θ (p * b))) ∧
      (rationalTwist β).centralizer p = (rationalTwist θ).centralizer (p * b) ∧
      ((rationalTwist β).IsConjugate ⊤ p q ↔
        (rationalTwist θ).IsConjugate ⊤ (p * b) (q * b)) ∧
      (StableInChart β p q ↔ StableInChart θ (p * b) (q * b))) ∧
    (∀ (ω : rationalPoints G →* ℂˣ),
      (∃ z, FixedCentral θ z ∧ ω z ≠ 1) →
      ∀ f : rationalPoints G → ℂ,
        (∀ g x, f ((rationalTwist θ).conj g x) = (ω g : ℂ) * f x) → f = 0) ∧
    (∀ p q : rationalPoints G, (rationalTwist (Iso.refl G)).conj p q = p⁻¹ * q * p)

end Langlands.Endoscopy.MW
