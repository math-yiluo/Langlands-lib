import Langlands.Endoscopy.Rigid.Global.PointedObstruction

/-! # The image of localization on the original rigid pointed sets

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, Corollary 3.8.2.
-/

namespace Langlands.Endoscopy.Rigid.Global

open Galois GroupScheme.AlgebraicFundamentalGroup

universe u

/-- Every localization of a global rigid class is trivial at almost all places.
A family of local rigid classes trivial at almost all places is a localization
exactly when its projected local duality coordinates sum to zero. -/
def PointedImageStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
    (S : Tower F), S.Admissible ιF → ∀ ξ : BandH2 ιF, ξ.IsCanonical S →
    ∀ E : PExtension ιF, E.Represents ξ →
    ∀ (W : LocalExtensions F) (hW : W.IsCanonical) (L : ∀ v, LocalizingMap v E (W v))
      (X : ReductiveObject F) (h : X.IsValid (AlgebraicClosure F)),
      (∀ x : SchemeRigidH1 X.z E, {v | schemeLocalization X.z (L v) x ≠ localTrivial W X v}.Finite) ∧
      ∀ (a : CompatibleChoices X.q) (y : RestrictedRigidH1 W X),
        pointedObstruction ιF hW h a y = 0 ↔
          ∃ x : SchemeRigidH1 X.z E, ∀ v, schemeLocalization X.z (L v) x = y.val v

end Langlands.Endoscopy.Rigid.Global
