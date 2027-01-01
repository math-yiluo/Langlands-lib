import Langlands.Endoscopy.Archimedean.SplitHeightMap
import Langlands.Endoscopy.MW.WeylParameters

/-! # Real heights under transport of twisted Levi spaces -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Archimedean

open SimultaneousTransfer MW MW.LeviSpace

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}

/-- The point of the ambient twisted space in left coordinates at the Levi origin. -/
def leviPoint (A : LeviSpace θ) (x : rationalPoints A.M) : rationalPoints G :=
  rationalPoints.map A.m x * A.origin.z

/-- Conjugation acts linearly on group heights. In the left coordinates of
independently chosen origins, it adds the height of the transported origin. -/
def LeviHeightTransportStatement : Prop :=
  ∀ {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}, FiniteGeometricOuterOrder θ →
    ∀ (A B : LeviSpace θ) (g : rationalPoints G), A.Transports B g →
    ∃ (e : A.M ≅ B.M) (y : rationalPoints B.M),
      e.hom ≫ B.m = A.m ≫ (G.innerIso g).hom ∧
      A.origin.actM.hom ≫ e.hom = e.hom ≫ B.origin.actM.hom ≫ (B.M.innerIso y).hom ∧
      leviPoint B y = twistedConjugate θ g A.origin.z ∧
      (∀ x z, leviPoint B z = twistedConjugate θ g (leviPoint A x) ↔
        z = rationalPoints.map e.hom x * y) ∧
      ∀ (C : A.Center) (D : B.Center) (p : ParameterMap C D (A.coset g)),
        IsHeightMap C D e.hom p.linear.toLinearMap ∧
        (∀ a b, IsSplitHeight C a → IsSplitHeight D b → ∀ x,
          p.linear (a x) = b (rationalPoints.map e.hom x) ∧
          ∀ z, leviPoint B z = twistedConjugate θ g (leviPoint A x) →
            b z = p.linear (a x) + b y) ∧
        ∀ (E : SplitCenter θ) P Q, IsHeightMap C E A.m P → IsHeightMap D E B.m Q →
          Q.comp p.linear.toLinearMap = P

end Langlands.Endoscopy.Archimedean
