import Langlands.Ngo.Hitchin.FrameFiberDifference
import Langlands.AlgebraicGeometry.AlgebraicSpace.FppfQuotientRepresentability

/-! # Descent of the chart object along a cover by frames -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open Langlands.CategoryTheory.PseudofunctorPointFiber
open Langlands.CategoryTheory.PseudofunctorSquareGluing
open Langlands.AlgebraicGeometry.AlgebraicSpace (generate_singleton_mem_fppfTopology)

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

variable {B : Scheme.{u}} (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1})
  {U T : Over B} (A : F.obj (.mk (op U))) {Z : Over T} (a : Z.left ⟶ U)

/-- A cocycle on a cover `Z` written in chart coordinates. The two
objects on an overlap are obtained by pulling `A` back directly. -/
structure FrameChartCocycle where
  arrow {Y : Over T} (v w : Y ⟶ Z) :
    (F.map (v.left ≫ a).op.toLoc).toFunctor.obj A ⟶ (F.map (w.left ≫ a).op.toLoc).toFunctor.obj A
  self {Y : Over T} (v : Y ⟶ Z) : arrow v v = 𝟙 _
  trans {Y : Over T} (v w r : Y ⟶ Z) : arrow v w ≫ arrow w r = arrow v r
  natural {Y Y' : Over T} (v w : Y ⟶ Z) (g : Y' ⟶ Y) (v' w' : Y' ⟶ Z)
    (hv : g ≫ v = v') (hw : g ≫ w = w') :
    pullHom (arrow v w) g.left (v'.left ≫ a) (w'.left ≫ a)
      (by rw [← hv, Over.comp_left, Category.assoc]) (by rw [← hw, Over.comp_left, Category.assoc]) =
    arrow v' w'

namespace FrameChartCocycle
variable {F A a} (K : FrameChartCocycle F A (Z := Z) a)

attribute [reassoc] trans

/-- Change from direct to iterated pullbacks on the overlap. -/
def transition {Y : Over T} (v w : Y ⟶ Z) :
    (F.map v.left.op.toLoc).toFunctor.obj ((F.map a.op.toLoc).toFunctor.obj A) ⟶
      (F.map w.left.op.toLoc).toFunctor.obj ((F.map a.op.toLoc).toFunctor.obj A) :=
  (F.mapComp' a.op.toLoc v.left.op.toLoc (v.left ≫ a).op.toLoc (toLoc_comp rfl)).inv.toNatTrans.app A ≫
    K.arrow v w ≫
      (F.mapComp' a.op.toLoc w.left.op.toLoc (w.left ≫ a).op.toLoc (toLoc_comp rfl)).hom.toNatTrans.app A

theorem transition_natural {Y Y' : Over T} (v w : Y ⟶ Z) (g : Y' ⟶ Y) (v' w' : Y' ⟶ Z)
    (hv : g ≫ v = v') (hw : g ≫ w = w') :
    pullHom (K.transition v w) g.left v'.left w'.left
      (by rw [← hv, Over.comp_left]) (by rw [← hw, Over.comp_left]) = K.transition v' w' := by
  have hv' : g.left ≫ v.left = v'.left := by rw [← hv, Over.comp_left]
  have hw' : g.left ≫ w.left = w'.left := by rw [← hw, Over.comp_left]
  have hd : g.left ≫ v.left ≫ a = v'.left ≫ a := by rw [← Category.assoc, hv']
  have he : g.left ≫ w.left ≫ a = w'.left ≫ a := by rw [← Category.assoc, hw']
  unfold transition
  rw [← K.natural v w g v' w' hv hw]
  simp only [pullHom, Functor.map_comp, Category.assoc]
  rw [mapComp'_hom_app_map_inv_app_assoc a v.left g.left _ _ _ rfl hv' hd A,
    map_hom_app_mapComp'_inv_app a w.left g.left _ _ _ rfl hw' he A]

/-- The descent datum on the single covering map. -/
def data : F.DescentData (fun _ : PUnit.{1} => Z.hom) where
  obj _ := (F.map a.op.toLoc).toFunctor.obj A
  hom Y q _ _ v w hv hw := K.transition (Y := Over.mk q) (Over.homMk v hv) (Over.homMk w hw)
  pullHom_hom Y' Y g q q' hq _ _ v w hv hw v' w' hv' hw' :=
    K.transition_natural (Y := Over.mk q) (Y' := Over.mk q')
      (Over.homMk v hv) (Over.homMk w hw) (Over.homMk g hq)
      (Over.homMk v' (by dsimp; rw [← hv', Category.assoc, hv, hq]))
      (Over.homMk w' (by dsimp; rw [← hw', Category.assoc, hw, hq]))
      (Over.OverMorphism.ext hv') (Over.OverMorphism.ext hw')
  hom_self Y q _ v hv := by simp [transition, K.self]
  hom_comp Y q _ _ _ v w r hv hw hr := by
    simp only [transition, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc]
    congr 1
    exact K.trans_assoc (Y := Over.mk q) (Over.homMk v hv) (Over.homMk w hw) (Over.homMk r hr) _

variable {Q : F.obj (.mk (op T))}
  (e : K.data ≅ (F.toDescentData (fun _ : PUnit.{1} => Z.hom)).obj Q)

/-- A comparison to effective descent data gives the identifying isomorphism
on the cover. -/
def comparison :
    (F.map a.op.toLoc).toFunctor.obj A ≅ (F.map Z.hom.op.toLoc).toFunctor.obj Q where
  hom := e.hom.hom PUnit.unit
  inv := e.inv.hom PUnit.unit
  hom_inv_id := congrArg (fun i => Pseudofunctor.DescentData.Hom.hom i PUnit.unit) e.hom_inv_id
  inv_hom_id := congrArg (fun i => Pseudofunctor.DescentData.Hom.hom i PUnit.unit) e.inv_hom_id

theorem comparison_comm {Y : Over T} (v w : Y ⟶ Z) :
    pullHom (K.comparison e).hom v.left (v.left ≫ a) Y.hom rfl v.w =
      K.arrow v w ≫ pullHom (K.comparison e).hom w.left (w.left ≫ a) Y.hom rfl w.w := by
  have he := e.hom.comm Y.hom (i₁ := PUnit.unit) (i₂ := PUnit.unit) v.left w.left v.w w.w
  change (F.map v.left.op.toLoc).toFunctor.map (K.comparison e).hom ≫
      (F.mapComp' Z.hom.op.toLoc v.left.op.toLoc Y.hom.op.toLoc
        (toLoc_comp v.w)).inv.toNatTrans.app Q ≫
      (F.mapComp' Z.hom.op.toLoc w.left.op.toLoc Y.hom.op.toLoc
        (toLoc_comp w.w)).hom.toNatTrans.app Q =
    K.transition v w ≫ (F.map w.left.op.toLoc).toFunctor.map (K.comparison e).hom at he
  rw [map_eq_pullHom (K.comparison e).hom v.left (v.left ≫ a) Y.hom rfl v.w,
    map_eq_pullHom (K.comparison e).hom w.left (w.left ≫ a) Y.hom rfl w.w] at he
  rw [← cancel_mono ((F.mapComp' Z.hom.op.toLoc w.left.op.toLoc Y.hom.op.toLoc
    (toLoc_comp w.w)).hom.toNatTrans.app Q)]
  simpa [transition, cancel_epi] using he

theorem comparison_arrow {Y : Over T} (v w : Y ⟶ Z) :
    (restrict F A Q v ⟨a, K.comparison e⟩).2.hom ≫
      (restrict F A Q w ⟨a, K.comparison e⟩).2.inv = K.arrow v w := by
  rw [← cancel_mono (restrict F A Q w ⟨a, K.comparison e⟩).2.hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact K.comparison_comm e v w

/-- Descent on the frame cover produces an object and an identification
whose changes on overlaps are the prescribed chart arrows. -/
theorem effective [F.IsStack (Scheme.fppfTopology.over B)]
    [Flat Z.hom.left] [LocallyOfFinitePresentation Z.hom.left] [Surjective Z.hom.left] :
    ∃ (Q : F.obj (.mk (op T)))
      (c : (F.map a.op.toLoc).toFunctor.obj A ≅ (F.map Z.hom.op.toLoc).toFunctor.obj Q),
      ∀ {Y : Over T} (v w : Y ⟶ Z),
        (restrict F A Q v ⟨a, c⟩).2.hom ≫ (restrict F A Q w ⟨a, c⟩).2.inv = K.arrow v w := by
  let p := fun _ : PUnit.{1} => Z.hom
  have hp : Sieve.ofArrows _ p ∈ (Scheme.fppfTopology.over B) T := by
    unfold p
    rw [Sieve.ofArrows, Presieve.ofArrows_pUnit]
    exact generate_singleton_mem_fppfTopology Z.hom
  let := F.isEquivalence_toDescentData p hp
  let e := ((F.toDescentData p).objObjPreimageIso K.data).symm
  exact ⟨_, K.comparison e, fun v w => K.comparison_arrow e v w⟩

end FrameChartCocycle
end Langlands.Ngo.Hitchin
