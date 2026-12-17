import Langlands.GroupScheme.Loop.LatticeBaseChangeProof
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! # The functor of GL lattices -/

noncomputable section

universe u

open CategoryTheory

namespace Langlands.GroupScheme.Loop

/-- Change the coefficients of a lattice. -/
def Lattice.map {r : ℕ} {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (L : Lattice r A) : Lattice r B :=
  ⟨Lattice.extend f L.val, ((latticeBaseChange L).2 f).1⟩

/-- The GL affine Grassmannian in its lattice model, evaluated on arbitrary test algebras. -/
def lattices (k : CommRingCat.{u}) (r : ℕ) : CommAlgCat.{u} k ⥤ Type u where
  obj A := Lattice r A
  map f := ↾(Lattice.map f.hom.toRingHom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun L => Subtype.ext (latticeBaseChange L).1
  map_comp f g := ConcreteCategory.hom_ext _ _ fun L => Subtype.ext
    ((((latticeBaseChange L).2 f.hom.toRingHom).2.2.1 g.hom.toRingHom).symm)

end Langlands.GroupScheme.Loop
