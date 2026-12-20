import Langlands.Geometry.FirstChern
import Langlands.Geometry.DerivedChernProof

/-! # Additivity and functoriality of the bounded constructible first Chern class -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

universe u

namespace Langlands.Geometry

attribute [local instance 100001] RationalChern.derived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (X : Over (Spec (.of k)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

omit [IsSeparated X.hom] [Fact (ringChar k).Prime] in
/-- The class sends tensor products to sums. -/
lemma firstChern_mul (L M : X.left.Pic) :
    firstChern ℓ X (L * M) = firstChern ℓ X L + firstChern ℓ X M := by
  ext1
  exact DerivedChern.additive ℓ X.left (firstChern_exact ℓ X) L M

variable {X} {Y : Over (Spec (.of k))}
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- The class is natural under pullback with the canonical unit and Tate comparisons. -/
lemma firstChern_pullback (g : Y ⟶ X) (L : X.left.Pic) :
    (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).map (firstChern ℓ X L) ≫
        (boundedConstructibleUpperStarTateTwistIso ℓ g 1 2).hom =
      (Functor.Monoidal.εIso (boundedConstructibleUpperStar
        (Profinite.padicAlgClRingObj ℓ) ℓ g)).inv ≫ firstChern ℓ Y (Scheme.Pic.map g.left L) := by
  have := neZero_natCast_of_ringChar_ne ℓ (k := k)
  ext1
  exact DerivedChern.naturality ℓ g.left X.hom (firstChern_exact ℓ Y) (firstChern_exact ℓ X) L

/-- Additivity and pullback of the bounded constructible Kummer class. -/
theorem firstChern_properties : FirstChernStatement.{u} := by
  intro ℓ _ k _ _ _ X _ _ _
  exact ⟨firstChern_mul ℓ X, fun _ _ _ _ => firstChern_pullback ℓ⟩

end Langlands.Geometry
