import Langlands.Ngo.Hitchin.Picard
import Langlands.GroupScheme.TorsorPseudofunctor
import Langlands.GroupScheme.TorsorProductMaps
import Mathlib.CategoryTheory.IsomorphismClasses

/-! # Restriction and contracted products of framed torsors -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin.FramedTorsor

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} (G : GroupScheme S) {U V W : Over S}
  {A : Over U.left} {B : Over V.left} {C : Over W.left}

/-- Framed torsors under the group pulled back to the test scheme. -/
abbrev Fiber (U : Over S) (A : Over U.left) :=
  FramedTorsor ((GroupScheme.baseChange U.hom).obj G) A

variable (f : U ⟶ V) (i : A.left ⟶ B.left) (hi : i ≫ B.hom = A.hom ≫ f.left)

/-- Restrict a framed torsor along a commutative square of marks. -/
def restrictObj (P : Fiber G V B) : Fiber G U A where
  torsor := (FppfTorsor.reindex G f).obj P.torsor
  frame := (P.torsor.pullbackPointsEquiv f.left A).symm
    (Over.homMk i hi ≫ P.frame)

@[reassoc (attr := simp)]
lemma restrictObj_projection (P : Fiber G V B) :
    (restrictObj G f i hi P).frame.left ≫ FppfTorsor.projection G f P.torsor =
      i ≫ P.frame.left := by
  exact congrArg (fun t => t.left)
    ((P.torsor.pullbackPointsEquiv f.left A).apply_symm_apply (Over.homMk i hi ≫ P.frame))

lemma frame_ext {P : FppfTorsor.Fiber G V}
    {a b : A ⟶ ((FppfTorsor.reindex G f).obj P).X}
    (e : a.left ≫ FppfTorsor.projection G f P = b.left ≫ FppfTorsor.projection G f P) :
    a = b := by
  apply (P.pullbackPointsEquiv f.left A).injective
  exact Over.OverMorphism.ext e

/-- Restriction acts on isomorphisms by restriction of the underlying torsor maps. -/
def restrict : Fiber G V B ⥤ Fiber G U A where
  obj := restrictObj G f i hi
  map {P Q} a := ⟨(FppfTorsor.reindex G f).map a.torsorMap, by
    apply frame_ext G f (P := Q.torsor)
    rw [Over.comp_left, Category.assoc, FppfTorsor.reindex_map_projection,
      restrictObj_projection_assoc, restrictObj_projection, ← Category.assoc]
    exact congrArg (fun t => i ≫ t.left) a.comm⟩
  map_id P := Hom.ext ((FppfTorsor.reindex G f).map_id P.torsor)
  map_comp a b := Hom.ext ((FppfTorsor.reindex G f).map_comp a.torsorMap b.torsorMap)

/-- Restriction along identity maps preserves the framed object up to isomorphism. -/
def restrictId (P : Fiber G U A) :
    restrictObj G (𝟙 U) (𝟙 A.left) (by simp) P ⟶ P where
  torsorMap := FppfTorsor.reindexIdHom G U P.torsor
  comm := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, FppfTorsor.reindexIdHom_left, restrictObj_projection, Category.id_comp]

variable (g : V ⟶ W) (j : B.left ⟶ C.left) (hj : j ≫ C.hom = B.hom ≫ g.left)

/-- Comparison between the iterated and direct restrictions. -/
def restrictComp (P : Fiber G W C) :
    restrictObj G f i hi (restrictObj G g j hj P) ⟶
      restrictObj G (f ≫ g) (i ≫ j) (by
        rw [Category.assoc, hj, ← Category.assoc, hi, Category.assoc, Over.comp_left]) P where
  torsorMap := FppfTorsor.reindexCompHom G f g P.torsor
  comm := by
    apply frame_ext G (f ≫ g) (P := P.torsor)
    rw [Over.comp_left, Category.assoc, FppfTorsor.reindexComp_projection]
    erw [restrictObj_projection_assoc G f i hi (restrictObj G g j hj P),
      restrictObj_projection, restrictObj_projection, Category.assoc]

section Product
variable {H : GroupScheme S} [IsCommMonObj H.X] {Z : Over S}
  (P Q : FramedTorsor H Z) (D : FppfTorsor.ContractedProduct P.torsor Q.torsor)

/-- The induced framing on the contracted product. -/
def product : FramedTorsor H Z where
  torsor := D.Q
  frame := lift P.frame Q.frame ≫ D.q

/-- The isomorphism induced on framed products by isomorphisms of both factors. -/
def productMap {P' Q' : FramedTorsor H Z}
    (E : FppfTorsor.ContractedProduct P'.torsor Q'.torsor) (a : P ⟶ P') (b : Q ⟶ Q') :
    P.product Q D ⟶ P'.product Q' E where
  torsorMap := D.map E a.torsorMap b.torsorMap
  comm := by
    change (lift P.frame Q.frame ≫ D.q) ≫ _ = lift P'.frame Q'.frame ≫ E.q
    rw [Category.assoc, D.lift_map, a.comm, b.comm]

/-- Interchanging the factors also preserves the specified framing. -/
def productSymm (E : FppfTorsor.ContractedProduct Q.torsor P.torsor) :
    P.product Q D ⟶ Q.product P E where
  torsorMap := D.braiding E
  comm := by
    change (lift P.frame Q.frame ≫ D.q) ≫ _ = lift Q.frame P.frame ≫ E.q
    rw [Category.assoc, D.lift_braiding]

end Product
end Langlands.Ngo.Hitchin.FramedTorsor
