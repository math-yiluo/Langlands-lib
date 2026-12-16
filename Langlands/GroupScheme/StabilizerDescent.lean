import Langlands.GroupScheme.StabilizerTransport
import Langlands.GroupScheme.HomScheme.ConjugationMap

/-! # Canonical comparison of fpqc-locally conjugate stabilizers -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G : GroupScheme S} {Z T : Over S}
  (b : SchemeAction G Z) (x y : T ⟶ Z)

/-- A point of the ambient group after base change to `U` carries `x` to `y`. -/
def Carries {U : Over T.left} (g : U ⟶ ((baseChange T.hom).obj G).X) : Prop :=
  b.act (baseChangePointsEquiv T.hom G U g) (basePoint U ≫ x) = basePoint U ≫ y

/-- After restriction to any test, the morphism is induced by conjugation
by every element carrying the first point to the second. -/
def IsCanonicalTransport (e : fibreGroup b x ≅ fibreGroup b y) : Prop :=
  ∀ (V : Over T.left) (g : V ⟶ ((baseChange T.hom).obj G).X), Carries b x y g →
    (baseChange V.hom).map (e.hom ≫ fibreInclusion b y) =
      HomScheme.conjugationFamily (fibreInclusion b x) g

/-- The canonical isomorphism exists as soon as there is a local transporter
and the source stabilizer is commutative. -/
def StabilizerDescentStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z T : Over S} [IsSeparated Z.hom]
    (b : SchemeAction G Z) (x y : T ⟶ Z) [IsCommMonObj (fibreGroup b x).X]
    (U : Over T.left) [Flat U.hom] [Surjective U.hom] [QuasiCompact U.hom]
    (g : U ⟶ ((baseChange T.hom).obj G).X), Carries b x y g →
    ∃! e : fibreGroup b x ≅ fibreGroup b y, IsCanonicalTransport b x y e

end Langlands.GroupScheme.ActionStabilizer
