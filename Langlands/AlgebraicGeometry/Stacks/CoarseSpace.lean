import Langlands.AlgebraicGeometry.AlgebraicSpace.Basic
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Coarse algebraic spaces for stacks in groupoids -/

universe u

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Stacks

variable {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1})

/-- Isomorphism classes in each test category, before any sheafification. -/
def isoClasses : AlgebraicSpace.Presheaf S where
  obj T := isomorphismClasses.obj (F.obj (.mk T))
  map f := isomorphismClasses.map (F.map f.toLoc)
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Quotient.inductionOn x fun y => Quotient.sound ?_
    exact ⟨(Cat.Hom.toNatIso (F.mapId (.mk T))).app y⟩
  map_comp {T U V} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Quotient.inductionOn x fun y => Quotient.sound ?_
    exact ⟨(Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)).app y⟩

variable {F} {G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}

/-- The class represented by a given object over `T`. -/
def classOf {T : Over S} (x : F.obj (.mk (op T))) : (isoClasses F).obj (op T) :=
  Quotient.mk (isIsomorphicSetoid _) x

lemma classOf_eq_iff {T : Over S} (x y : F.obj (.mk (op T))) :
    classOf (F := F) x = classOf (F := F) y ↔ Nonempty (x ≅ y) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The component functors descend to a natural map on isomorphism classes. -/
def isoClassesMap (α : Pseudofunctor.StrongTrans F G) : isoClasses F ⟶ isoClasses G where
  app T := isomorphismClasses.map (α.app (.mk T))
  naturality T U f := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Quotient.inductionOn x fun y => Quotient.sound ?_
    exact ⟨(Cat.Hom.toNatIso (α.naturality f.toLoc)).app y⟩

@[simp]
lemma isoClassesMap_id : isoClassesMap (𝟙 F) = 𝟙 (isoClasses F) := by
  ext T x
  exact Quotient.inductionOn x fun _ => rfl

@[simp]
lemma isoClassesMap_comp (α : Pseudofunctor.StrongTrans F G) (β : Pseudofunctor.StrongTrans G H) :
    isoClassesMap (α.vcomp β) = isoClassesMap α ≫ isoClassesMap β := by
  ext T x
  exact Quotient.inductionOn x fun _ => rfl

/-- A coarse map induces a bijection on all geometric points and is initial
among maps to algebraic spaces over the given base. -/
structure IsCoarseSpace {A : AlgebraicSpace S} (p : isoClasses F ⟶ A.presheaf) : Prop where
  geometric : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (CommRingCat.of K) ⟶ S),
    Function.Bijective (p.app (op (Over.mk x)))
  universal : ∀ B : AlgebraicSpace S,
    Function.Bijective (fun f : A ⟶ B => p ≫ AlgebraicSpace.hom f)

/-- A chosen coarse space and its map. -/
structure CoarseSpace (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}) where
  space : AlgebraicSpace S
  π : isoClasses F ⟶ space.presheaf
  isCoarse : IsCoarseSpace π

namespace CoarseSpace

variable (A : CoarseSpace F) (B : CoarseSpace G) (C : CoarseSpace H)

def desc {X : AlgebraicSpace S} (f : isoClasses F ⟶ X.presheaf) : A.space ⟶ X :=
  ((A.isCoarse.universal X).surjective f).choose

@[simp, reassoc]
lemma fac {X : AlgebraicSpace S} (f : isoClasses F ⟶ X.presheaf) :
    A.π ≫ AlgebraicSpace.hom (A.desc f) = f :=
  ((A.isCoarse.universal X).surjective f).choose_spec

lemma hom_ext {X : AlgebraicSpace S} (f g : A.space ⟶ X)
    (h : A.π ≫ AlgebraicSpace.hom f = A.π ≫ AlgebraicSpace.hom g) : f = g :=
  (A.isCoarse.universal X).injective h

/-- The algebraic space morphism induced by a morphism of stacks. -/
def map (α : Pseudofunctor.StrongTrans F G) : A.space ⟶ B.space :=
  A.desc (isoClassesMap α ≫ B.π)

@[simp, reassoc]
lemma map_fac (α : Pseudofunctor.StrongTrans F G) :
    A.π ≫ AlgebraicSpace.hom (A.map B α) = isoClassesMap α ≫ B.π := A.fac _

@[simp]
lemma map_id : A.map A (𝟙 F) = 𝟙 A.space := by
  apply A.hom_ext
  rw [map_fac, isoClassesMap_id, Category.id_comp]
  exact (Category.comp_id A.π).symm

lemma map_comp (α : Pseudofunctor.StrongTrans F G) (β : Pseudofunctor.StrongTrans G H) :
    A.map C (α.vcomp β) = A.map B α ≫ B.map C β := by
  apply A.hom_ext
  change _ = A.π ≫ AlgebraicSpace.hom (A.map B α) ≫ AlgebraicSpace.hom (B.map C β)
  rw [map_fac, isoClassesMap_comp, map_fac_assoc, map_fac, Category.assoc]

/-- Canonical isomorphism between two choices over the same stack. -/
def uniqueIso (D : CoarseSpace F) : A.space ≅ D.space where
  hom := A.desc D.π
  inv := D.desc A.π
  hom_inv_id := by
    apply A.hom_ext
    change A.π ≫ AlgebraicSpace.hom (A.desc D.π) ≫ AlgebraicSpace.hom (D.desc A.π) = A.π ≫ 𝟙 _
    rw [fac_assoc, fac, Category.comp_id]
  inv_hom_id := by
    apply D.hom_ext
    change D.π ≫ AlgebraicSpace.hom (D.desc A.π) ≫ AlgebraicSpace.hom (A.desc D.π) = D.π ≫ 𝟙 _
    rw [fac_assoc, fac, Category.comp_id]

end CoarseSpace

end Langlands.AlgebraicGeometry.Stacks
