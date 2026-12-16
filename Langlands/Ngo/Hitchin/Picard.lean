import Langlands.Ngo.Hitchin.Higgs
import Langlands.Ngo.Hitchin.Cameral
import Langlands.AbelianScheme.KernelBaseChange

/-! # Picard and Higgs fibres, with trivializations at a mark

Ngô, §§4.3.1–4.3.2 and §§4.5.6–4.5.7. The regular centralizer on the
twisted Chevalley scheme is pulled back along the family of parameters.
-/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {S : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (a : Parameter X C S)

/-- The commutative group scheme `J_a` on the curve family. -/
abbrev centralizer := (CommGroupScheme.baseChange a.left).obj J

/-- The groupoid of `J_a`-torsors in §4.3.1. -/
abbrev Picard := FppfTorsor (centralizer X J a).toGrp

theorem centralizer_smooth [Smooth J.X.hom] : Smooth (centralizer X J a).X.hom :=
  inferInstanceAs (Smooth (Limits.pullback.snd J.X.hom a.left))

/-- The full groupoid of pairs having specified characteristic `a`. -/
abbrev HiggsFiber {G : GroupScheme X.left} {V : Over X.left} [ModObj G.X V]
    (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) :=
  InducedCategory (Higgs X G V S)
    (fun P : {P : Higgs X G V S // characteristicParameter X χ h P = a} => P.val)

section Framing

variable {Y : Scheme.{u}} (H : GroupScheme Y) (Z : Over Y)

/-- A framed torsor has a lift of the specified map `Z ⟶ Y`. -/
structure FramedTorsor where
  torsor : FppfTorsor H
  frame : Z ⟶ torsor.X

namespace FramedTorsor

variable {H Z} (P Q : FramedTorsor H Z)

/-- Equivariant isomorphisms carrying the chosen lift to the chosen lift. -/
@[ext] structure Hom where
  torsorMap : P.torsor ⟶ Q.torsor
  comm : P.frame ≫ torsorMap.iso.hom = Q.frame

instance : Groupoid (FramedTorsor H Z) where
  Hom := Hom
  id P := ⟨𝟙 P.torsor, Category.comp_id _⟩
  comp f g := ⟨f.torsorMap ≫ g.torsorMap, by
    change _ ≫ f.torsorMap.iso.hom ≫ g.torsorMap.iso.hom = _
    rw [← Category.assoc, f.comm, g.comm]⟩
  inv f := ⟨Groupoid.inv f.torsorMap, by
    change _ ≫ f.torsorMap.iso.inv = _
    rw [← f.comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)
  inv_comp f := Hom.ext (Groupoid.inv_comp _)
  comp_inv f := Hom.ext (Groupoid.comp_inv _)

/-- Forgetting the framing retains the full torsor and the underlying arrow. -/
def forget (H : GroupScheme Y) (Z : Over Y) : FramedTorsor H Z ⥤ FppfTorsor H where
  obj P := P.torsor
  map f := f.torsorMap

instance : (forget H Z).Faithful where
  map_injective h := Hom.ext h

instance : MulAction (Z ⟶ H.X) (FramedTorsor H Z) where
  smul g P := ⟨P.torsor, g • P.frame⟩
  one_smul P := by change mk P.torsor ((1 : Z ⟶ H.X) • P.frame) = P; rw [one_smul]
  mul_smul g k P := by
    change mk P.torsor ((g * k) • P.frame) = mk P.torsor (g • k • P.frame)
    rw [mul_smul]

/-- Translate the framing, leaving the torsor and its isomorphisms unchanged. -/
def translate (g : Z ⟶ H.X) : FramedTorsor H Z ⥤ FramedTorsor H Z where
  obj P := g • P
  map e := ⟨e.torsorMap, by
    change (g • _) ≫ e.torsorMap.iso.hom = g • _
    rw [e.torsorMap.equivariant, e.comm]⟩

/-- Equivariant maps with a prescribed value at one framing can be
adjusted to any other framing by a unique group element. -/
theorem existsUnique_translate (e : P.torsor ⟶ Q.torsor) :
    ∃! g : Z ⟶ H.X, g • (P.frame ≫ e.iso.hom) = Q.frame :=
  Q.torsor.simplyTransitive _ _

end FramedTorsor
end Framing

variable (x : S ⟶ X)

/-- The test scheme over the curve family given by the marked section. -/
abbrev markedTest : Over (family X S).left :=
  (Over.map (mark X x)).obj (Over.mk (𝟙 S.left))

/-- The groupoid of `J_a`-torsors with a trivialization at `x`. -/
abbrev rigidifiedPicard := FramedTorsor (centralizer X J a).toGrp (markedTest X x)

/-- A framing is a section of the pullback of the torsor to the mark. -/
def framingEquiv (P : Picard X J a) :
    (markedTest X x ⟶ P.X) ≃ (Over.mk (𝟙 S.left) ⟶ (P.pullback (mark X x)).X) :=
  (Over.mapPullbackAdj (mark X x)).homEquiv _ _

/-- The regular centralizer at the marked point. -/
abbrev markedGroup := (CommGroupScheme.baseChange (mark X x)).obj (centralizer X J a)

/-- Sections of the marked group identify multiplicatively with the group
of changes of framing. -/
def framingGroupEquiv :
    (Over.mk (𝟙 S.left) ⟶ (markedGroup X J a x).X) ≃*
      (markedTest X x ⟶ (centralizer X J a).X) :=
  baseChangePointsEquiv (mark X x) (centralizer X J a).toGrp (Over.mk (𝟙 S.left))

/-- Change a rigidification by a section of the marked group scheme. -/
def changeFraming (g : Over.mk (𝟙 S.left) ⟶ (markedGroup X J a x).X) :
    rigidifiedPicard X J a x ⥤ rigidifiedPicard X J a x :=
  FramedTorsor.translate (framingGroupEquiv X J a x g)

end Langlands.Ngo.Hitchin
