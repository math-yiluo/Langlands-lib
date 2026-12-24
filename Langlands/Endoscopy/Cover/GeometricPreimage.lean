import Langlands.GroupScheme.AlgebraicFundamentalGroup
import Langlands.GroupScheme.AutomorphicAction
import Langlands.GroupScheme.Rational.ProductDetection

/-! # The auxiliary torus for the maximal-torus lift -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj
open GroupScheme GroupScheme.AlgebraicFundamentalGroup

universe u

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  (a : Choice k G) (A : AutomorphicAction a.torus.toGrp a.cover)

/-- Compatibility with conjugation, the preimage torus and its inner action
on every test scheme. -/
def IsGeometricConjugation : Prop :=
  ∀ {X : _root_.CategoryTheory.Over (Spec (CommRingCat.of k))},
    (∀ (t : X ⟶ a.torus.X) (c : X ⟶ a.cover.X),
      A.act t c ≫ (a.covering ≫ a.derivedInclusion).hom.hom =
        (t ≫ a.inclusion.hom.hom) * (c ≫ (a.covering ≫ a.derivedInclusion).hom.hom) *
          (t ≫ a.inclusion.hom.hom)⁻¹) ∧
    (∀ (t : X ⟶ a.torus.X) (u : X ⟶ a.scTorus.X),
      A.act t (u ≫ a.scInclusion.hom.hom) = u ≫ a.scInclusion.hom.hom) ∧
    (∀ (u : X ⟶ a.scTorus.X) (c : X ⟶ a.cover.X),
      A.act (u ≫ (CommGroupScheme.groupHom a.scToTorus).hom.hom) c =
        (u ≫ a.scInclusion.hom.hom) * c * (u ≫ a.scInclusion.hom.hom)⁻¹)

/-- The inverse image of the second maximal torus inside the semidirect product.
The map `y` records the first coordinate, which satisfies a twisted product law. -/
structure GeometricPreimage (b : Choice k G) (R : CommGroupScheme (Spec (CommRingCat.of k))) where
  i : a.scTorus ⟶ R
  r : R ⟶ b.torus
  t : R ⟶ a.torus
  y : R.X ⟶ a.cover.X
  pb : IsPullback (lift y (CommGroupScheme.groupHom t).hom.hom)
    (CommGroupScheme.groupHom r).hom.hom
    (subgroupProductMap (a.covering ≫ a.derivedInclusion) a.inclusion) b.inclusion.hom.hom
  yi : (CommGroupScheme.groupHom i).hom.hom ≫ y = a.scInclusion.hom.hom⁻¹
  ti : i ≫ t = a.scToTorus
  ri : i ≫ r = 0
  mul : ∀ {X : _root_.CategoryTheory.Over (Spec (CommRingCat.of k))} (x z : X ⟶ R.X),
    (x * z) ≫ y = (x ≫ y) * A.act (x ≫ (CommGroupScheme.groupHom t).hom.hom) (z ≫ y)

/-- One algebraic action gives a preimage torus for every second maximal torus. -/
def GeometricPreimageStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k))) (a : Choice k G),
    ∃ A : AutomorphicAction a.torus.toGrp a.cover, IsGeometricConjugation a A ∧
      ∀ b : Choice k G, ∃ R : CommGroupScheme (Spec (CommRingCat.of k)),
        IsTorus R.toGrp ∧ Nonempty (GeometricPreimage a A b R)

end Langlands.Endoscopy.Cover
