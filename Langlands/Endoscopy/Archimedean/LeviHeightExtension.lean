import Langlands.Endoscopy.Archimedean.LeviHeightTransport
import Langlands.Endoscopy.Archimedean.LeviEnumeration

/-! # Extension of a space height to larger twisted Levis -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Archimedean
open SimultaneousTransfer MW MW.LeviSpace

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}

/-- Projection of split parameters induced by an ordinary Levi inclusion over the ambient group. -/
def IsLeviProjection (A B : LeviSpace θ) (C : A.Center) (D : B.Center)
    (P : C.parameters →ₗ[ℝ] D.parameters) : Prop :=
  ∃ i : A.M ⟶ B.M, i ≫ B.m = A.m ∧ IsHeightMap C D i P

/-- The height on the larger space is left equivariant and its restriction
to the smaller space is the projection of the prescribed height there. -/
def ExtendsLeviHeight (A B : LeviSpace θ) (C : A.Center) (D : B.Center)
    (P : C.parameters →ₗ[ℝ] D.parameters) (b : rationalPoints B.M → D.parameters)
    (F : rationalPoints A.M → C.parameters) (K : rationalPoints B.M → D.parameters) : Prop :=
  (∀ x z, K (x * z) = b x + K z) ∧
  ∀ x z, leviPoint B z = leviPoint A x → K z = P (F x)

/-- The extension rule is unique, respects projection to the ambient space,
and carries Weyl covariance from the base to all larger spaces. -/
def LeviHeightExtensionStatement : Prop :=
  ∀ {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}, FiniteGeometricOuterOrder θ →
    ∀ (A B : LeviSpace θ) (C : A.Center) (D : B.Center), LeviInclusion A B →
      (∃! P, IsLeviProjection A B C D P) ∧
      ∀ P, IsLeviProjection A B C D P →
        (∀ a b, IsSplitHeight C a → IsSplitHeight D b → ∀ F,
          (∀ x z, F (x * z) = a x + F z) → ∃! K, ExtendsLeviHeight A B C D P b F K) ∧
        (∀ (E : SplitCenter θ) Q R, IsHeightMap D E B.m Q → IsHeightMap C E A.m R →
          Q.comp P = R ∧ ∀ b h, IsSplitHeight D b → IsSplitHeight E h →
          ∀ F K, ExtendsLeviHeight A B C D P b F K → ∀ c,
          (∀ x, R (F x) = c + h (leviPoint A x)) →
          ∀ z, Q (K z) = c + h (leviPoint B z)) ∧
        ∀ (B' : LeviSpace θ) (D' : B'.Center) P', LeviInclusion A B' →
          IsLeviProjection A B' C D' P' → ∀ g, A.Transports A g → B.Transports B' g →
          ∀ (p : ParameterMap C C (A.coset g)) (q : ParameterMap D D' (B.coset g)),
          q.linear.toLinearMap.comp P = P'.comp p.linear.toLinearMap ∧
          ∀ b b', IsSplitHeight D b → IsSplitHeight D' b' →
          ∀ F K K', ExtendsLeviHeight A B C D P b F K → ExtendsLeviHeight A B' C D' P' b' F K' →
          (∀ x z, leviPoint A z = twistedConjugate θ g (leviPoint A x) → F z = p.linear (F x)) →
          ∀ x z, leviPoint B' z = twistedConjugate θ g (leviPoint B x) → K' z = q.linear (K x)

end Langlands.Endoscopy.Archimedean
