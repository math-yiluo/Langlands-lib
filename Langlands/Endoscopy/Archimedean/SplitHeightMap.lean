import Langlands.Endoscopy.Archimedean.RealSplitHeight
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Linear maps between real split heights -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Archimedean

open SimultaneousTransfer MW RealTorusSpace

variable {G H : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {β : H ≅ H}

/-- Pullback preserves invariant characters and the linear map on split
parameters is dual to that pullback. -/
def IsHeightMap (C : SplitCenter θ) (D : SplitCenter β) (f : G ⟶ H)
    (P : C.parameters →ₗ[ℝ] D.parameters) : Prop :=
  ∀ χ, characterRestrict β.hom χ = χ →
    characterRestrict θ.hom (characterRestrict f χ) = characterRestrict f χ ∧
    ∀ v, splitEval D χ (P v) = splitEval C (characterRestrict f χ) v

/-- A morphism intertwining the twists up to inner automorphism induces
transport of heights. The map also describes projections for Levi inclusions. -/
def SplitHeightMapStatement : Prop :=
  ∀ {G H : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {β : H ≅ H},
    IsConnectedReductive H → FiniteGeometricOuterOrder β →
    ∀ (C : SplitCenter θ) (D : SplitCenter β) (f : G ⟶ H) (y : rationalPoints H),
    θ.hom ≫ f = f ≫ β.hom ≫ (H.innerIso y).hom →
      (∃! P, IsHeightMap C D f P) ∧
      ∀ P, IsHeightMap C D f P →
        (∀ a b, IsSplitHeight C a → IsSplitHeight D b →
          ∀ x, P (a x) = b (rationalPoints.map f x)) ∧
        (∀ u : C.torus ⟶ D.torus, CommGroupScheme.groupHom u ≫ D.i = C.i ≫ f →
          P = cocharacterMapReal u) ∧
        (∀ j : D.torus ⟶ C.torus, CommGroupScheme.groupHom j ≫ C.i ≫ f = D.i →
          ∀ v, P (cocharacterMapReal j v) = v) ∧
        ∀ {K : GroupScheme (Spec (CommRingCat.of ℝ))} {τ : K ≅ K}
          (E : SplitCenter τ) (g : H ⟶ K) (Q : D.parameters →ₗ[ℝ] E.parameters),
          IsHeightMap D E g Q → IsHeightMap C E (f ≫ g) (Q.comp P)

end Langlands.Endoscopy.Archimedean
