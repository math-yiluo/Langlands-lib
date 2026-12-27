import Langlands.GroupScheme.TorsorPatchBaseChange
import Langlands.Ngo.Hitchin.FrameTestIso

/-! # Pulling the coefficient group back before forming framed fibres -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

namespace FramedTorsor

variable {S : Scheme.{u}} {G H : GroupScheme S} (e : G ≅ H) (Z : Over S)

/-- Transport the action along an isomorphism of groups, retaining the frame. -/
def changeGroup : FramedTorsor G Z ⥤ FramedTorsor H Z where
  obj P := ⟨P.torsor.changeGroup e, P.frame⟩
  map a := ⟨a.torsorMap.changeGroup e, a.comm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Transport back along the inverse acts by the identity on the torsor scheme. -/
def changeGroupCancelIso : changeGroup e Z ⋙ changeGroup e.symm Z ≅ 𝟭 _ :=
  NatIso.ofComponents (fun P => (Groupoid.isoEquivHom _ _).symm
    ⟨P.torsor.changeGroupCancel e, Category.comp_id _⟩)
    (fun a => Hom.ext ((FppfTorsor.changeGroupCancelIso e).hom.naturality a.torsorMap))

instance : (changeGroup e Z).IsEquivalence := Functor.IsEquivalence.mk'
  (changeGroup e.symm Z) (changeGroupCancelIso e Z).symm (changeGroupCancelIso e.symm Z)

end FramedTorsor

namespace MarkedTests
open Langlands.GroupScheme.FppfTorsor

variable {B S : Scheme.{u}} (G : GroupScheme S) (C : Over S)

private lemma compare_trans {Y : Scheme.{u}} {K H H' R : GroupScheme Y}
    (P : FppfTorsor K) (e : K ≅ H) (d : H ≅ R) (e' : K ≅ H') (d' : H' ≅ R)
    (h : e ≪≫ d = e' ≪≫ d') {Z : Over Y} (x : Z ⟶ P.X) :
    Nonempty ((⟨(P.changeGroup e).changeGroup d, x⟩ : FramedTorsor R Z) ⟶
      ⟨(P.changeGroup e').changeGroup d', x⟩) := by
  let a : (⟨(P.changeGroup e).changeGroup d, x⟩ : FramedTorsor R Z) ⟶
      ⟨P.changeGroup (e ≪≫ d), x⟩ := ⟨P.changeGroupTrans e d, Category.comp_id _⟩
  let b : (⟨(P.changeGroup e').changeGroup d', x⟩ : FramedTorsor R Z) ⟶
      ⟨P.changeGroup (e' ≪≫ d'), x⟩ := ⟨P.changeGroupTrans e' d', Category.comp_id _⟩
  rw [h] at a
  exact ⟨a ≫ Groupoid.inv b⟩

variable (L : Over B ⥤ Over C.left) (m : ∀ V : Over B, V.left ⟶ (L.obj V).left)
  (hm : ∀ {V W : Over B} (g : V ⟶ W), g.left ≫ m W = m V ≫ (L.map g).left)

/-- Compare forming torsors under the group pulled back to `C` with forming
ordinary fibres for `G` on the composite test functor. -/
def coefficientComparison :
    (⟨(baseChange C.hom).obj G, L, m, hm⟩ : MarkedTests B C.left).Comparison
      (S' := S) ⟨G, L ⋙ Over.map C.hom, m, hm⟩ where
  functor V := FramedTorsor.changeGroup
    (Patch.BaseChange.group G C.hom (L.obj V)) (Over.mk (m V))
  equiv V := FramedTorsor.instIsEquivalenceChangeGroup _ _
  compat {V W} g P := by
    let f := L.map g
    let e := Patch.BaseChange.group G C.hom (L.obj W)
    let d := groupComparison G ((Over.map C.hom).map f)
    let x := (FramedTorsor.restrictObj ((baseChange C.hom).obj G) (A := Over.mk (m V))
      (B := Over.mk (m W)) f g.left (hm g) P).frame
    obtain ⟨a⟩ := compare_trans (P.torsor.pullback f.left) _ _ _ _
      (Patch.BaseChange.group_square G C.hom f) x
    let b : (⟨(P.torsor.changeGroup e |>.pullback f.left |>.changeGroup d), x⟩ :
        FramedTorsor _ (Over.mk (m V))) ⟶
        ⟨((P.torsor.pullback f.left).changeGroup ((baseChange f.left).mapIso e)).changeGroup d, x⟩ :=
      ⟨(P.torsor.changeGroupPullback e f.left).changeGroup d, Category.comp_id _⟩
    exact ⟨Groupoid.inv a ≫ Groupoid.inv b⟩

end MarkedTests
end Langlands.Ngo.Hitchin
