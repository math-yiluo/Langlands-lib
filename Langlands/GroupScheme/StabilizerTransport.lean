import Langlands.GroupScheme.SchemeActionStabilizer
import Langlands.GroupScheme.CocharacterTransport
import Langlands.GroupScheme.InnerAutomorphism
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Fibres of a stabilizer and transport by conjugation -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G : GroupScheme S} {Z T : Over S} (b : SchemeAction G Z)

/-- The family of stabilizers over the test scheme of `x`. -/
abbrev fibreGroup (x : T ⟶ Z) : GroupScheme T.left :=
  (GroupScheme.baseChange x.left).obj (stabilizerGroup b)

/-- The inclusion of the stabilizer of `x` in the group over the test scheme. -/
abbrev fibreInclusion (x : T ⟶ Z) : fibreGroup b x ⟶ (GroupScheme.baseChange T.hom).obj G :=
  fibreHom b x.left x.w

/-- Transport of stabilizers is induced by the inner automorphism of the ambient group. -/
def IsTransport (x y : T ⟶ Z) (g : T ⟶ G.X) (e : fibreGroup b x ≅ fibreGroup b y) : Prop :=
  e.hom ≫ fibreInclusion b y = fibreInclusion b x ≫
    (((GroupScheme.baseChange T.hom).obj G).innerIso
      ((baseChangeBasePointsEquiv T.hom G).symm g)).hom

/-- Closedness, identification on all tests, transport and independence of the transporter
when the source stabilizer is commutative. -/
def FibreTransportStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S} [IsSeparated Z.hom]
    (b : SchemeAction G Z),
    IsClosedSubgroup (stabilizerHom b) ∧
    ∀ {T : Over S} (x : T ⟶ Z),
      IsClosedSubgroup (fibreInclusion b x) ∧
      (∀ (U : Over T.left) (h : U ⟶ ((GroupScheme.baseChange T.hom).obj G).X),
        h ∈ (SubgroupFunctor.range (fibreInclusion b x)).carrier U ↔
          b.act (baseChangePointsEquiv T.hom G U h) (basePoint U ≫ x) = basePoint U ≫ x) ∧
      ∀ (y : T ⟶ Z) (g : T ⟶ G.X), b.act g x = y →
        (∃! e : fibreGroup b x ≅ fibreGroup b y, IsTransport b x y g e) ∧
        (IsCommMonObj (fibreGroup b x).X → ∀ (g' : T ⟶ G.X), b.act g' x = y →
          ∀ e : fibreGroup b x ≅ fibreGroup b y, IsTransport b x y g e → IsTransport b x y g' e)


end Langlands.GroupScheme.ActionStabilizer
