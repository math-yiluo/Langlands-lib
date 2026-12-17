import Langlands.AlgebraicGeometry.BundlePatch
import Langlands.GroupScheme.TorsorPatchRefinement

/-! # Change of diagrams in vector bundle patching -/

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open Langlands.GroupScheme.FppfTorsor.Patch

noncomputable section

namespace Langlands.AlgebraicGeometry.BundlePatch

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Coherence

variable {X Y Z W V A : Scheme.{u}}

/-- Composition of module pullbacks with a prescribed composite. -/
def compIso (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (e : f ≫ g = h) :
    pullback g ⋙ pullback f ≅ pullback h :=
  pullbackComp f g ≪≫ pullbackCongr e

/-- Comparison of the pullbacks around a commutative square. -/
def squareIso (f : X ⟶ Y) (g : Y ⟶ Z) (p : X ⟶ W) (q : W ⟶ Z) (e : f ≫ g = p ≫ q) :
    pullback g ⋙ pullback f ≅ pullback q ⋙ pullback p :=
  compIso f g e ≪≫ (pullbackComp p q).symm

lemma square_comp (f : X ⟶ Y) (g : Y ⟶ Z) (p : X ⟶ W) (q : W ⟶ Z)
    (e : f ≫ g = p ≫ q) {h : X ⟶ Z} (a : p ≫ q = h) (M : Z.Modules) :
    (squareIso f g p q e).hom.app M ≫ (compIso p q a).hom.app M =
      (compIso f g (e.trans a)).hom.app M := by
  subst h
  change ((compIso f g e).hom.app M ≫ (pullbackComp p q).inv.app M) ≫
    ((pullbackComp p q).hom.app M ≫ 𝟙 _) = (compIso f g e).hom.app M
  rw [Category.comp_id, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

lemma comp_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    {p : X ⟶ Z} {q : Y ⟶ W} {t : X ⟶ W}
    (a : f ≫ g = p) (b : g ≫ h = q) (c : p ≫ h = t) (d : f ≫ q = t)
    (M : W.Modules) :
    (pullback f).map ((compIso g h b).hom.app M) ≫ (compIso f q d).hom.app M =
      (compIso f g a).hom.app ((pullback h).obj M) ≫ (compIso p h c).hom.app M := by
  subst p q t
  have he := NatTrans.congr_app (pseudofunctor_associativity f g h) M
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp, eqToHom_app] at he
  simp only [compIso, pullbackCongr, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.comp_id]
  apply (cancel_epi ((pullback f).map ((pullbackComp g h).inv.app M))).mp
  apply (cancel_epi ((pullbackComp f (g ≫ h)).inv.app M)).mp
  rw [he, ← Functor.map_comp_assoc]
  simp

/-- Pasting two squares agrees with using their outside rectangle. -/
lemma paste (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (v : Y ⟶ V) (b : V ⟶ W)
    (w : X ⟶ A) (i : A ⟶ V) {k : A ⟶ W} {l : X ⟶ Z}
    (top : g ≫ h = v ≫ b) (bot : f ≫ v = w ≫ i)
    (a : i ≫ b = k) (c : f ≫ g = l) (out : l ≫ h = w ≫ k)
    (M : W.Modules) :
    (pullback f).map ((squareIso g h v b top).hom.app M) ≫
        (squareIso f v w i bot).hom.app ((pullback b).obj M) ≫
        (pullback w).map ((compIso i b a).hom.app M) =
      (compIso f g c).hom.app ((pullback h).obj M) ≫
        (squareIso l h w k out).hom.app M := by
  apply (cancel_mono ((compIso w k rfl).hom.app M)).mp
  have t : (w ≫ i) ≫ b = w ≫ k := by rw [Category.assoc, a]
  have s : f ≫ v ≫ b = w ≫ k := by rw [← Category.assoc, bot, t]
  rw [Category.assoc, Category.assoc, comp_assoc w i b rfl a t rfl,
    ← Category.assoc ((squareIso f v w i bot).hom.app _), square_comp,
    ← comp_assoc f v b bot rfl t s, ← Functor.map_comp_assoc, square_comp,
    comp_assoc f g h c top out s, Category.assoc, square_comp]

end Coherence

variable {S T : Scheme.{u}} (b : T ⟶ S)
  {U D K : Over S} {i : K ⟶ U} {j : K ⟶ D} {U' D' K' : Over T}
  (i' : K' ⟶ U') (j' : K' ⟶ D')
  (r : Refinement i j ((Over.map b).map i') ((Over.map b).map j'))

def leftIso : pullback r.u.left ⋙ pullback i'.left ≅ pullback i.left ⋙ pullback r.k.left :=
  squareIso _ _ _ _ (congrArg (fun z => z.left) r.left)

def rightIso : pullback r.d.left ⋙ pullback j'.left ≅ pullback j.left ⋙ pullback r.k.left :=
  squareIso _ _ _ _ (congrArg (fun z => z.left) r.right)

def legIso {V : Over S} {W : Over T} (u : (Over.map b).obj W ⟶ V) :
    pullback b ⋙ pullback W.hom ≅ pullback V.hom ⋙ pullback u.left :=
  squareIso _ _ _ _ (Over.w u).symm

/-- Pull back each part and conjugate the pulled-back comparison by the two
square isomorphisms. -/
def changeModules : Comparison i j ⥤ Comparison i' j' :=
  Comma.map (leftIso b i' j' r).hom (rightIso b i' j' r).inv

/-- Pullback of patching data along a morphism of spans. -/
def change : Patch i j ⥤ Patch i' j' :=
  (patchingDatum i' j').lift ((patchingDatum i j).ι ⋙ changeModules b i' j' r) fun x => by
    refine ⟨((pull r.u.left).obj ⟨x.obj.left, x.property.1⟩).property,
      ((pull r.d.left).obj ⟨x.obj.right, x.property.2.1⟩).property, ?_⟩
    have : IsIso x.obj.hom := x.property.2.2
    change IsIso ((leftIso b i' j' r).hom.app x.obj.left ≫ (pullback r.k.left).map x.obj.hom ≫
      (rightIso b i' j' r).inv.app x.obj.right)
    infer_instance

lemma overlap_comp (M : S.Modules) :
    (overlapIso i j).hom.app M ≫ (compIso j.left D.hom (Over.w j)).hom.app M =
      (compIso i.left U.hom (Over.w i)).hom.app M :=
  square_comp i.left U.hom j.left D.hom ((Over.w i).trans (Over.w j).symm) (Over.w j) M

lemma leg_paste {V : Over S} {W : Over T} (a : K ⟶ V) (a' : K' ⟶ W)
    (u : (Over.map b).obj W ⟶ V) (k : (Over.map b).obj K' ⟶ K)
    (h : a'.left ≫ u.left = k.left ≫ a.left) (M : S.Modules) :
    (pullback a'.left).map ((legIso b u).hom.app M) ≫
        (squareIso a'.left u.left k.left a.left h).hom.app ((pullback V.hom).obj M) ≫
        (pullback k.left).map ((compIso a.left V.hom (Over.w a)).hom.app M) =
      (compIso a'.left W.hom (Over.w a')).hom.app ((pullback b).obj M) ≫
        (legIso b k).hom.app M :=
  paste a'.left W.hom b u.left V.hom k.left a.left (Over.w u).symm h
    (Over.w a) (Over.w a') (Over.w k).symm M

lemma compatible (M : S.Modules) :
    (pullback i'.left).map ((legIso b r.u).hom.app M) ≫
        (leftIso b i' j' r).hom.app ((pullback U.hom).obj M) ≫
        (pullback r.k.left).map ((overlapIso i j).hom.app M) ≫
        (rightIso b i' j' r).inv.app ((pullback D.hom).obj M) =
      (overlapIso i' j').hom.app ((pullback b).obj M) ≫
        (pullback j'.left).map ((legIso b r.d).hom.app M) := by
  apply (cancel_mono ((rightIso b i' j' r).hom.app ((pullback D.hom).obj M) ≫
    (pullback r.k.left).map ((compIso j.left D.hom (Over.w j)).hom.app M))).mp
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp, overlap_comp, Category.assoc]
  have hl := leg_paste b i i' r.u r.k (congrArg (fun z => z.left) r.left) M
  have hr := leg_paste b j j' r.d r.k (congrArg (fun z => z.left) r.right) M
  unfold leftIso rightIso
  rw [hl, hr, ← Category.assoc, overlap_comp]

/-- Restriction of a pulled-back bundle agrees naturally with pulling back the patch. -/
def restrictIso : pull b ⋙ restrict i' j' ≅ restrict i j ⋙ change b i' j' r := by
  refine NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (Comma.isoMk
    ((legIso b r.u).app M.obj) ((legIso b r.d).app M.obj) (compatible b i' j' r M.obj))) ?_
  intro M N f
  ext : 2
  · exact (legIso b r.u).hom.naturality f.hom
  · exact (legIso b r.d).hom.naturality f.hom

/-- Gluing commutes with pullback whenever restriction is an equivalence on
both spans. -/
def glueIso [(restrict i j).IsEquivalence] [(restrict i' j').IsEquivalence] :
    (restrict i j).asEquivalence.inverse ⋙ pull b ≅
      change b i' j' r ⋙ (restrict i' j').asEquivalence.inverse :=
  Iso.isoCompInverse (H := (restrict i' j').asEquivalence)
    (Functor.associator (restrict i j).asEquivalence.inverse (pull b) (restrict i' j') ≪≫
      Functor.isoWhiskerLeft _ (restrictIso b i' j' r) ≪≫
      (restrict i j).asEquivalence.invFunIdAssoc _)

end Langlands.AlgebraicGeometry.BundlePatch
