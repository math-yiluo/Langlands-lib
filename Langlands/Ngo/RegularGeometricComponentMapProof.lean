import Langlands.Ngo.RegularGeometricComponentMap
import Langlands.Ngo.RegularCentralizerComponentsProof
import Langlands.GroupScheme.StabilizerCenterProof

/-! # Transport of the centre component map to the algebraic closure -/

universe u

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.IdentityComponent Langlands.GroupScheme.Descent

namespace Langlands.Ngo

/-- An isomorphism of group schemes induces a bijection on the connected
components of the underlying schemes. -/
private theorem components_of_iso {S : Scheme.{u}} {H H' : GroupScheme S} (e : H ≅ H') :
    Function.Bijective e.hom.hom.hom.left.continuous.connectedComponentsMap := by
  have h {J J' : GroupScheme S} (u : J ≅ J') :
      Function.LeftInverse u.inv.hom.hom.left.continuous.connectedComponentsMap
        u.hom.hom.hom.left.continuous.connectedComponentsMap := by
    intro c
    obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
    change _root_.ConnectedComponents.mk ((u.hom ≫ u.inv).hom.hom.left x) =
      _root_.ConnectedComponents.mk x
    rw [u.hom_inv_id]
    rfl
  exact ⟨(h e).injective, (h e.symm).surjective⟩

/-- A commutative square of group scheme morphisms gives a commutative square
of maps on connected components. -/
private theorem components_square {S : Scheme.{u}} {Z H Z' H' : GroupScheme S}
    (f : Z ⟶ H) (g : Z' ⟶ H') (d : Z ≅ Z') (e : H ≅ H') (h : f ≫ e.hom = d.hom ≫ g)
    (c : _root_.ConnectedComponents Z.X.left) :
    e.hom.hom.hom.left.continuous.connectedComponentsMap
        (f.hom.hom.left.continuous.connectedComponentsMap c) =
      g.hom.hom.left.continuous.connectedComponentsMap
        (d.hom.hom.hom.left.continuous.connectedComponentsMap c) := by
  obtain ⟨v, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
  exact congrArg (fun f => _root_.ConnectedComponents.mk (f.hom.hom.left v)) h

open Langlands.GroupScheme.GaloisPointComparison

/-- If the base change of `f` to the algebraic closure is identified with `g`
by isomorphisms of source and target, then the geometric component map of `f`
is identified with the component map of `g`, and surjectivity of the latter
gives surjectivity of the former. -/
private theorem geometric_square {K : Type u} [Field K]
    {Z H : GroupScheme (Spec (CommRingCat.of K))}
    [Smooth Z.X.hom] [IsAffineHom Z.X.hom] [Smooth H.X.hom] [IsAffineHom H.X.hom]
    {Z' H' : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure K)))}
    (f : Z ⟶ H) (g : Z' ⟶ H') (d : baseChanged K (AlgebraicClosure K) Z ≅ Z')
    (e : baseChanged K (AlgebraicClosure K) H ≅ H')
    (h : (GroupScheme.baseChange (baseMap K (AlgebraicClosure K))).map f ≫ e.hom =
      d.hom ≫ g) :
    (∀ c, e.hom.hom.hom.left.continuous.connectedComponentsMap (geometricComponentMap K f c) =
      g.hom.hom.left.continuous.connectedComponentsMap
        (d.hom.hom.hom.left.continuous.connectedComponentsMap c)) ∧
    (Function.Surjective g.hom.hom.left.continuous.connectedComponentsMap →
      Function.Surjective (geometricComponentMap K f)) := by
  have he (c : GeometricComponents K Z) :=
    (congrArg e.hom.hom.hom.left.continuous.connectedComponentsMap
      (geometricComponentMap_apply K f c)).trans (components_square _ _ _ _ h c)
  refine ⟨he, ?_⟩
  intro hg y
  obtain ⟨v, hv⟩ := hg (e.hom.hom.hom.left.continuous.connectedComponentsMap y)
  obtain ⟨c, rfl⟩ := (components_of_iso d).surjective v
  exact ⟨c, (components_of_iso e).injective ((he c).trans hv)⟩

/-- The geometric component map of the centre-to-stabilizer homomorphism is
the component map of the centre-to-stabilizer homomorphism at the extended
Lie point, and it is surjective in the regular case. -/
theorem regularGeometricComponentMap : RegularGeometricComponentMapStatement.{u} := by
  intro k _ G _ b had
  obtain ⟨hb, hsur⟩ := regularCentralizerComponents G b had
  refine ⟨hb, ?_⟩
  intro Z z hz K _ _ x sZ aZ sH aH a φ e d
  have h := @geometric_square K _ _ _ sZ aZ sH aH _ _
    (centerToFibre b x z hz hb) (centerToFibre b (a ≫ x) z hz hb) d e
    (((stabilizerCenter b z hz hb).2 x).2 a)
  exact ⟨h.1, fun p hp hd => h.2 ((hsur z hz (AlgebraicClosure K) (a ≫ x)).2 p hp hd)⟩

end Langlands.Ngo

#print axioms Langlands.Ngo.regularGeometricComponentMap
