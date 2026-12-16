import Langlands.GroupScheme.TorsorPseudofunctor

/-! # Patching data for scheme torsors -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} (G : GroupScheme S) {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D)

/-- Torsors over two pieces with a specified identification on the overlap,
oriented from the first piece (the complement) to the second (the disc). -/
structure Patch where
  P : Fiber G U
  Q : Fiber G D
  e : (reindex G i).obj P ⟶ (reindex G j).obj Q

namespace Patch

variable {G i j} (A B : Patch G i j)

/-- Pairs of torsor isomorphisms which intertwine the overlap identifications. -/
@[ext] structure Hom where
  f : A.P ⟶ B.P
  g : A.Q ⟶ B.Q
  comm : (reindex G i).map f ≫ B.e = A.e ≫ (reindex G j).map g

variable {A B}

def Hom.symm (a : Hom A B) : Hom B A where
  f := a.f.symm
  g := a.g.symm
  comm := by
    apply (cancel_epi ((reindex G i).map a.f)).mp
    rw [← Category.assoc, ← Functor.map_comp, show a.f ≫ a.f.symm = 𝟙 _ from
      Groupoid.comp_inv a.f, CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc, a.comm,
      Category.assoc, ← Functor.map_comp, show a.g ≫ a.g.symm = 𝟙 _ from Groupoid.comp_inv a.g,
      CategoryTheory.Functor.map_id, Category.comp_id]

instance : Groupoid (Patch G i j) where
  Hom := Hom
  id A := ⟨𝟙 A.P, 𝟙 A.Q, by simp⟩
  comp a b := ⟨a.f ≫ b.f, a.g ≫ b.g, by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, b.comm, ← Category.assoc,
      a.comm, Category.assoc]⟩
  inv a := a.symm
  id_comp a := Hom.ext (Category.id_comp a.f) (Category.id_comp a.g)
  comp_id a := Hom.ext (Category.comp_id a.f) (Category.comp_id a.g)
  assoc a b c := Hom.ext (Category.assoc a.f b.f c.f) (Category.assoc a.g b.g c.g)
  inv_comp a := Hom.ext (Groupoid.inv_comp a.f) (Groupoid.inv_comp a.g)
  comp_inv a := Hom.ext (Groupoid.comp_inv a.f) (Groupoid.comp_inv a.g)

@[simp] lemma id_f (A : Patch G i j) : Hom.f (𝟙 A) = 𝟙 A.P := rfl
@[simp] lemma id_g (A : Patch G i j) : Hom.g (𝟙 A) = 𝟙 A.Q := rfl

@[simp] lemma comp_f {C : Patch G i j} (a : A ⟶ B) (b : B ⟶ C) :
    (a ≫ b).f = a.f ≫ b.f := rfl
@[simp] lemma comp_g {C : Patch G i j} (a : A ⟶ B) (b : B ⟶ C) :
    (a ≫ b).g = a.g ≫ b.g := rfl

variable (G i j)

/-- Projection to the first piece. -/
def fst : Patch G i j ⥤ Fiber G U where
  obj A := A.P
  map a := a.f

/-- Projection to the second piece. -/
def snd : Patch G i j ⥤ Fiber G D where
  obj A := A.Q
  map a := a.g

end Patch

/-- Restriction via either piece identifies naturally with direct restriction to the overlap. -/
def restrictComparison : pullbackFunctor G U.hom ⋙ reindex G i ≅ pullbackFunctor G K.hom :=
  pullbackComparisonNatIso U.hom i.left G K.hom (Over.w i)

/-- Canonical gluing isomorphism for the restrictions of a global torsor. -/
def restrictOverlap : pullbackFunctor G U.hom ⋙ reindex G i ≅
    pullbackFunctor G D.hom ⋙ reindex G j :=
  restrictComparison G i ≪≫ (restrictComparison G j).symm

/-- The restriction functor for a diagram with two pieces over a common base. -/
def restrictPatch : FppfTorsor G ⥤ Patch G i j where
  obj P := ⟨P.pullback U.hom, P.pullback D.hom, (restrictOverlap G i j).hom.app P⟩
  map a := ⟨(pullbackFunctor G U.hom).map a, (pullbackFunctor G D.hom).map a,
    (restrictOverlap G i j).hom.naturality a⟩
  map_id P := Patch.Hom.ext ((pullbackFunctor G U.hom).map_id P)
    ((pullbackFunctor G D.hom).map_id P)
  map_comp a b := Patch.Hom.ext ((pullbackFunctor G U.hom).map_comp a b)
    ((pullbackFunctor G D.hom).map_comp a b)

@[reassoc (attr := simp)]
lemma restrictPatch_e_comparison (P : FppfTorsor G) :
    ((restrictPatch G i j).obj P).e ≫ (restrictComparison G j).hom.app P =
      (restrictComparison G i).hom.app P := by
  change ((restrictComparison G i).hom.app P ≫ (restrictComparison G j).inv.app P) ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end Langlands.GroupScheme.FppfTorsor
