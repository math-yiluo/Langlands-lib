import Langlands.Endoscopy.Archimedean.LeviHeightTransport

/-! # Weyl normalization of real twisted Levi heights -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Archimedean
open SimultaneousTransfer MW MW.LeviSpace

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}

/-- Left translation, projection to the given ambient height and covariance
under all rational normalizers. Points are in left coordinates at the chosen origins. -/
def IsNormalizedLeviHeight (A : LeviSpace θ) (C : A.Center) (E : SplitCenter θ)
    (P : C.parameters →ₗ[ℝ] E.parameters) (a : rationalPoints A.M → C.parameters)
    (H : rationalPoints G → E.parameters) (F : rationalPoints A.M → C.parameters) : Prop :=
  (∀ x z, F (x * z) = a x + F z) ∧
  (∀ x, P (F x) = H (leviPoint A x)) ∧
  ∀ g : rationalPoints G, A.Transports A g → ∀ p : ParameterMap C C (A.coset g),
    ∀ x z, leviPoint A z = twistedConjugate θ g (leviPoint A x) → F z = p.linear (F x)

/-- The translation freedom left by the three normalization conditions. -/
def IsLeviHeightShift (A : LeviSpace θ) (C : A.Center) (E : SplitCenter θ)
    (P : C.parameters →ₗ[ℝ] E.parameters) (v : C.parameters) : Prop :=
  P v = 0 ∧ ∀ g : rationalPoints G, A.Transports A g →
    ∀ p : ParameterMap C C (A.coset g), p.linear v = v

/-- For any twisted Levi there is a projected Weyl-covariant extension of
its real group height. The difference of two such extensions is exactly a
constant Weyl-fixed vector in the kernel of the projection. -/
def LeviHeightNormalizationStatement : Prop :=
  ∀ {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}, FiniteGeometricOuterOrder θ →
    ∀ (A : LeviSpace θ) (C : A.Center) (E : SplitCenter θ),
      (∃! P, IsHeightMap C E A.m P) ∧
      ∀ P, IsHeightMap C E A.m P → Function.Surjective P ∧
        ∀ a h, IsSplitHeight C a → IsSplitHeight E h → ∀ b : E.parameters,
          let H := fun x => b + h x
          (∃ F, IsNormalizedLeviHeight A C E P a H F) ∧
          ∀ F, IsNormalizedLeviHeight A C E P a H F →
            ∀ K, IsNormalizedLeviHeight A C E P a H K ↔
              ∃ v, IsLeviHeightShift A C E P v ∧ ∀ x, K x = F x + v

end Langlands.Endoscopy.Archimedean
