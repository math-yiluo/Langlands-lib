import Langlands.Ngo.Hitchin.SectionRepresentation
import Langlands.Ngo.Hitchin.CameralNormalization

/-!
# The generically regular base under a change of ground scheme

For the passage to geometric pointed covers in Ngô §6.1, compare the
universal parameter on the changed curve with the original one. The
comparison also works for an arbitrary parameter and test scheme.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace

universe u

namespace Langlands.Ngo.Hitchin

variable {B₀ B : Scheme.{u}} {X₀ : Over B₀} {X : Over B}
  {b : B ⟶ B₀} {q : X.left ⟶ X₀.left} (h : IsPullback q X.hom X₀.hom b)
  {C₀ : Over X₀.left} {A₀ : Over B₀} {A : Over B}
  (f : (Over.map b).obj A ⟶ A₀) (a₀ : Parameter X₀ C₀ A₀)

/-- The parameter on the changed curve, with parameters indexed by `A`. -/
def changedParameter : Parameter X ((Over.pullback q).obj C₀) A :=
  changeParameter h ((Over.pullback X₀.hom).map f ≫ a₀)

/-- The underlying map from the changed family to the original family. -/
def changedFamilyMap : (family X A).left ⟶ (family X₀ A₀).left :=
  (WeilRestrictionBaseChange.testIso h A).hom.left ≫ ((Over.pullback X₀.hom).map f).left

/-- A comparison of families that intertwines their sections by the given
map of coefficient spaces. -/
structure ComparesParameters {C : Over X.left} (a : Parameter X C A)
    (p : C.left ⟶ C₀.left) (s : A.left ⟶ A₀.left)
    (t : (family X A).left ⟶ (family X₀ A₀).left) : Prop where
  cartesian : IsPullback t (projection X A) (projection X₀ A₀) s
  parameter_eq : a.left ≫ p = t ≫ a₀.left

/-- The changed parameter compares cartesian families. The regular base
is the inverse image of the original regular base, with the induced map
integral and surjective for an integral surjective change of ground
scheme and the corresponding change of parameter scheme. -/
def ParameterBaseChangeStatement : Prop :=
  ∀ (B₀ B : Scheme.{u}) (X₀ : Over B₀) (X : Over B)
    [Smooth X₀.hom] [Smooth X.hom] (b : B ⟶ B₀) (q : X.left ⟶ X₀.left)
    (h : IsPullback q X.hom X₀.hom b) (C₀ : Over X₀.left) (A₀ : Over B₀) (A : Over B)
    (f : (Over.map b).obj A ⟶ A₀) (a₀ : Parameter X₀ C₀ A₀) (rs₀ : C₀.left.Opens),
    let p : ((Over.pullback q).obj C₀).left ⟶ C₀.left := pullback.fst C₀.hom q
    let rs := p ⁻¹ᵁ rs₀
    let a := changedParameter h f a₀
    ComparesParameters a₀ a p f.left (changedFamilyMap h f) ∧
    genericallyRegular X rs a = f.left ⁻¹ᵁ genericallyRegular X₀ rs₀ a₀ ∧
    ∃! r : (regularBase X rs a).left ⟶ (regularBase X₀ rs₀ a₀).left,
      IsPullback r (regularInclusion X rs a).left (regularInclusion X₀ rs₀ a₀).left f.left ∧
      (IsPullback f.left A.hom A₀.hom b → IsIntegralHom b → Surjective b →
        IsIntegralHom r ∧ Surjective r)

end Langlands.Ngo.Hitchin
