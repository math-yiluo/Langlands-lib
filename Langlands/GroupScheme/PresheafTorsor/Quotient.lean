import Langlands.GroupScheme.PresheafTorsor
import Langlands.GroupScheme.SchemeAction
import Langlands.AlgebraicGeometry.AlgebraicSpace.Basic

/-! # The quotient groupoid using fppf sheaf torsors -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.GroupScheme.PresheafTorsor

universe u

variable {S : Scheme.{u}}

/-- Arrows whose domain admits a section of the presheaf. -/
def sectionSieve (F : (Over S)ᵒᵖ ⥤ Type (u + 1)) (T : Over S) : Sieve T where
  arrows U _ := Nonempty (F.obj (op U))
  downward_closed {U V} _ := by
    rintro ⟨x⟩ f
    exact ⟨F.map f.op x⟩

/-- A left torsor for a group scheme in fppf sheaves on schemes over `S`. -/
structure Fppf (G : GroupScheme S) where
  F : (Over S)ᵒᵖ ⥤ Type (u + 1)
  isSheaf : CategoryTheory.Presheaf.IsSheaf (Scheme.fppfTopology.over S) F
  action : Action G F
  locallyNonempty : ∀ T : Over S, sectionSieve F T ∈ (Scheme.fppfTopology.over S) T

/-- An object over `S` of the quotient of `Z` by `G`. Both actions are left actions. -/
structure QuotientObject (G : GroupScheme S) (Z : Over S) [ModObj G.X Z] where
  P : Fppf G
  a : P.F ⟶ (schemeYoneda S).obj Z
  equivariant : ∀ {T : Over S} (g : T ⟶ G.X) (x : P.F.obj (op T)),
    (a.app (op T) (P.action.act g x)).down = g • (show T ⟶ Z from (a.app (op T) x).down)

namespace QuotientObject

variable {G : GroupScheme S} {Z : Over S} [ModObj G.X Z]

/-- Equivariant isomorphisms of torsors respecting the maps to the scheme. -/
@[ext] structure Hom (A B : QuotientObject G Z) where
  e : A.P.F ≅ B.P.F
  equivariant : ∀ {T : Over S} (g : T ⟶ G.X) (x : A.P.F.obj (op T)),
    e.hom.app (op T) (A.P.action.act g x) = B.P.action.act g (e.hom.app (op T) x)
  comm : e.hom ≫ B.a = A.a

variable {A B C : QuotientObject G Z}

/-- Reversing the isomorphism preserves equivariance and the map to `Z`. -/
def Hom.symm (f : Hom A B) : Hom B A where
  e := f.e.symm
  equivariant {T} g x := by
    apply (f.e.app (op T)).toEquiv.injective
    change f.e.hom.app _ (f.e.inv.app _ _) = f.e.hom.app _ (A.P.action.act g _)
    rw [f.equivariant]
    simp
  comm := by rw [Iso.symm_hom, ← f.comm, f.e.inv_hom_id_assoc]

/-- Composition of quotient arrows comes from composition of torsor isomorphisms. -/
def Hom.trans (f : Hom A B) (g : Hom B C) : Hom A C where
  e := f.e ≪≫ g.e
  equivariant {T} h x := by
    simp only [Iso.trans_hom, NatTrans.comp_app, types_comp_apply, f.equivariant, g.equivariant]
  comm := by rw [Iso.trans_hom, Category.assoc, g.comm, f.comm]

instance : Groupoid (QuotientObject G Z) where
  Hom := Hom
  id A := ⟨Iso.refl A.P.F, fun _ _ => rfl, Category.id_comp _⟩
  comp f g := f.trans g
  inv f := f.symm
  id_comp f := by apply Hom.ext; simp [Hom.trans]
  comp_id f := by apply Hom.ext; simp [Hom.trans]
  assoc f g h := by apply Hom.ext; simp [Hom.trans]
  inv_comp f := by apply Hom.ext; simp [Hom.symm, Hom.trans]
  comp_inv f := by apply Hom.ext; simp [Hom.symm, Hom.trans]

end QuotientObject
end Langlands.GroupScheme.PresheafTorsor
