import Langlands.Ngo.Hitchin.HiggsFiberStack
import Langlands.Ngo.Hitchin.KostantDiscQuotient

/-! # The value of the Hitchin fibre stack at the parameter scheme -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (a : Parameter X C A) {G : GroupScheme X.left} {V : Over X.left} [ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ)

private def transportParameter {T : Scheme.{u}} (w : T ⟶ B)
    (b : Parameter X C (Over.mk w)) (v : T ⟶ B) (hv : 𝟙 T ≫ w = v) :
    HiggsFiber X b χ h ≌ HiggsFiber X ((Over.pullback X.hom).map
      (Over.homMk (𝟙 T) hv : Over.mk v ⟶ Over.mk w) ≫ b) χ h := by
  have e : w = v := (Category.id_comp _).symm.trans hv
  cases e
  have he : (Over.homMk (𝟙 T) hv : Over.mk w ⟶ Over.mk w) = 𝟙 _ := by ext1; rfl
  rw [he, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The identity test recovers pairs of characteristic `a` on the original family. -/
def higgsFiberAtParameter : HiggsFiber X a χ h ≌
    (higgsFiberStack X a χ h).obj (.mk (op (Over.mk (𝟙 A.left)))) :=
  (transportParameter X χ h A.hom a (𝟙 A.left ≫ A.hom) rfl).trans
    (higgsFiberStackEquivalence X a χ h (Over.mk (𝟙 A.left)))

namespace DiscProduct.ProductPresentation

variable {S : Type (u+1)} [Category.{u} S] {p : S ⥤ HiggsFiber X a χ h}
  (b : ProductPresentation p)

/-- The diagonal groupoid computes the value of the stack at the identity test. -/
def atParameter : b.arrows.Object ≌
    (higgsFiberStack X a χ h).obj (.mk (op (Over.mk (𝟙 A.left)))) :=
  b.equivalence.trans (higgsFiberAtParameter X a χ h)

/-- On the original factors the comparison is the given gluing functor. -/
def atParameterIso : b.arrows.project ⋙ (b.atParameter X a χ h).functor ≅
    p ⋙ (higgsFiberAtParameter X a χ h).functor :=
  (Functor.associator b.arrows.project b.arrows.comparison
    (higgsFiberAtParameter X a χ h).functor).symm ≪≫
    Functor.isoWhiskerRight b.arrows.factorization (higgsFiberAtParameter X a χ h).functor

end DiscProduct.ProductPresentation
end Langlands.Ngo.Hitchin
