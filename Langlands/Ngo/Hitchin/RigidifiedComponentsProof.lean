import Langlands.Ngo.Hitchin.RigidifiedComponents
import Langlands.AlgebraicGeometry.GeometricallyConnectedDescent
import Langlands.AlgebraicGeometry.ComponentConstantRationalMaps

/-! # Geometric components of the rigidified Picard functor -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme
open Langlands.AlgebraicGeometry (componentScheme componentι componentOpen mem_componentOpen
  geometricallyConnected_of_surjective_baseChange)
open Langlands.AlgebraicGeometry.ComponentConstant (sectionComponent_surjective representative)

namespace Langlands.Ngo.Hitchin
namespace RigidifiedRepresentation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

private theorem torsor_connected {S : Scheme.{u}} {G : GroupScheme S}
    [GeometricallyConnected G.X.hom] (P : FppfTorsor G) [ConnectedSpace S] :
    ConnectedSpace P.X.left := by
  have h : (ModObj.leftSMul G.X P.X).left ≫ pullback.snd P.X.hom P.X.hom =
      pullback.snd G.X.hom P.X.hom :=
    congrArg CommaMorphism.left (ModObj.leftSMul_snd (M := G.X) (X := P.X))
  have : IsIso (ModObj.leftSMul G.X P.X).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (ModObj.leftSMul G.X P.X)))
  have : GeometricallyConnected (pullback.snd P.X.hom P.X.hom) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected
      (ModObj.leftSMul G.X P.X).left, h]
    infer_instance
  have := geometricallyConnected_of_surjective_baseChange P.X.hom P.X.hom
  exact GeometricallyConnected.connectedSpace P.X.hom P.X.hom.isOpenMap

private lemma gc_of_iso {S : Scheme.{u}} {G H : GroupScheme S} (e : G ≅ H)
    (h : GeometricallyConnected H.X.hom) : GeometricallyConnected G.X.hom := by
  have : IsIso e.hom.hom.hom.left :=
    inferInstanceAs (IsIso (((Grp.forget (Over S)) ⋙ Over.forget S).map e.hom))
  rw [← Over.w e.hom.hom.hom, MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected]
  exact h

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (a : Parameter X C A) (x : A ⟶ X)

private abbrev markAt (T : Over A.left) := markedTest X (testProjection A T ≫ x)

private lemma mark_connected [GeometricallyConnected (markedGroup X J a x).X.hom]
    (T : Over A.left) :
    GeometricallyConnected ((baseChange (markAt X x T).hom).obj
      (testCentralizer X J a T).toGrp).X.hom := by
  have h : (markAt X x T).hom ≫ (testParameter X a T).left =
      T.hom ≫ mark X x ≫ a.left := by
    change (𝟙 _ ≫ mark X (testProjection A T ≫ x)) ≫
        ((Over.pullback X.hom).map (testProjection A T)).left ≫ a.left = _
    rw [Category.id_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp [mark, testProjection]
  apply gc_of_iso (Descent.pullbackComparison _ _ _ h J.toGrp)
  apply gc_of_iso (Descent.pullbackComparison (mark X x ≫ a.left) T.hom _ rfl J.toGrp).symm
  have hg := gc_of_iso (Descent.pullbackComparison a.left (mark X x) _ rfl J.toGrp).symm
    (show GeometricallyConnected (markedGroup X J a x).X.hom from inferInstance)
  exact MorphismProperty.pullback_snd _ _ hg

section Comparisons
open FppfTorsor

variable {Y : Scheme.{u}} (G : GroupScheme Y) {U V : Over Y}

@[reassoc] private lemma map_fst {D F : Scheme.{u}} (b : D ⟶ F)
    {L M : GroupScheme F} (f : L ⟶ M) :
    ((baseChange b).map f).hom.hom.left ≫ pullback.fst M.X.hom b =
      pullback.fst L.X.hom b ≫ f.hom.hom.left :=
  pullback.lift_fst _ _ _

/-- Restricting at a section of `p` gives the same group comparison whether
we work over the original base or first pull the group back to `U`. -/
private lemma comparison_section (p : V ⟶ U) (i : U ⟶ V)
    (j : Over.mk (𝟙 U.left) ⟶ Over.mk p.left) (hj : i.left = j.left) :
    (baseChange i.left).mapIso (groupComparison G p) ≪≫ groupComparison G i =
      (Descent.pullbackComparison p.left i.left (𝟙 _) (by rw [hj]; exact Over.w j)
        ((baseChange U.hom).obj G)) ≪≫ baseChangeIdIso ((baseChange U.hom).obj G) := by
  apply Iso.ext
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [groupComparison, Iso.trans_hom, Functor.mapIso_hom, Grp.comp_hom_hom,
      Over.comp_left, Category.assoc, Descent.pullbackComparison_hom_fst,
      baseChangeIdIso_hom_left]
    rw [map_fst_assoc, Descent.pullbackComparison_hom_fst]
  · exact (Over.w _).trans (Over.w _).symm

private def sectionIso (p : V ⟶ U) (i : U ⟶ V)
    (j : Over.mk (𝟙 U.left) ⟶ Over.mk p.left) (hj : i.left = j.left)
    (P : Fiber ((baseChange U.hom).obj G) (Over.mk p.left)) :
    (reindex G i).obj (P.changeGroup (groupComparison G p)) ≅
      ((reindex ((baseChange U.hom).obj G) j).obj P).changeGroup
        (baseChangeIdIso ((baseChange U.hom).obj G)) := by
  let e := groupComparison G p
  let d := groupComparison G i
  let a := (baseChange i.left).mapIso e
  let b := Descent.pullbackComparison p.left i.left (𝟙 _) (by rw [hj]; exact Over.w j)
    ((baseChange U.hom).obj G)
  let c := baseChangeIdIso ((baseChange U.hom).obj G)
  refine (Groupoid.isoEquivHom _ _).symm ?_
  refine ((P.changeGroupPullback e i.left).changeGroup d) ≫
    (P.pullback i.left).changeGroupTrans a d ≫ ?_
  have h : a ≪≫ d = b ≪≫ c := comparison_section G p i j hj
  rw [h]
  refine ((P.pullback i.left).changeGroupTrans b c).symm ≫ ?_
  let j' : Over.mk (𝟙 U.left) ⟶ Over.mk p.left :=
    Over.homMk i.left (by rw [hj]; exact Over.w j)
  change ((reindex ((baseChange U.hom).obj G) j').obj P).changeGroup c ⟶ _
  rw [show j' = j from Over.OverMorphism.ext hj]
  exact 𝟙 _

private theorem reindexAlongIso {U V : Over Y} (e : U ≅ V) :
    (reindex G e.hom).EssSurj where
  mem_essImage P := ⟨(reindex G e.inv).obj P, ⟨(reindexComp G e.hom e.inv).app P ≪≫
    eqToIso (by rw [Iso.hom_inv_id] : (reindex G (e.hom ≫ e.inv)).obj P =
      (reindex G (𝟙 U)).obj P) ≪≫ (reindexId G U).app P⟩⟩

variable (p : V ⟶ U) {W : Over U.left} (e : Over.mk p.left ≅ W)

private abbrev view : Fiber ((baseChange U.hom).obj G) W ⥤ Fiber G V :=
  reindex ((baseChange U.hom).obj G) e.hom ⋙ changeGroupFunctor (groupComparison G p)

private theorem view_surj (P : Fiber G V) : ∃ Q, Nonempty ((view G p e).obj Q ≅ P) := by
  let H := (baseChange U.hom).obj G
  let d := groupComparison G p
  obtain ⟨Q, ⟨f⟩⟩ := @CategoryTheory.Functor.EssSurj.mem_essImage _ _ _ _ _ (reindexAlongIso H e) (P.changeGroup d.symm)
  exact ⟨Q, ⟨(changeGroupFunctor d).mapIso f ≪≫
    (Groupoid.isoEquivHom _ _).symm (P.changeGroupCancel d.symm)⟩⟩

private def view_iso (i : U ⟶ V) (j : Over.mk (𝟙 U.left) ⟶ W)
    (hj : i.left ≫ e.hom.left = j.left) (P : Fiber ((baseChange U.hom).obj G) W) :
    (reindex G i).obj ((view G p e).obj P) ≅
      ((reindex ((baseChange U.hom).obj G) j).obj P).changeGroup
        (baseChangeIdIso ((baseChange U.hom).obj G)) := by
  let H := (baseChange U.hom).obj G
  have h : i.left = (j ≫ e.inv).left := by
    rw [Over.comp_left, ← hj, Category.assoc, ← Over.comp_left, Iso.hom_inv_id, Over.id_left]
    exact (Category.comp_id _).symm
  refine sectionIso G p i (j ≫ e.inv) h ((reindex H e.hom).obj P) ≪≫ ?_
  refine (changeGroupFunctor (baseChangeIdIso H)).mapIso
    ((reindexComp H (j ≫ e.inv) e.hom).app P ≪≫ ?_)
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Comparisons

variable {K : Type u} [Field K] (s : Spec (CommRingCat.of K) ⟶ A.left)

private abbrev testOver (S : Over (Spec (CommRingCat.of K))) := (Over.map s).obj S

private def toGeometric (S : Over (Spec (CommRingCat.of K))) : testOver s S ⟶ Over.mk s :=
  Over.homMk S.hom rfl

variable {S : Over (Spec (CommRingCat.of K))}

private def atPoint (r : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ S) :
    Over.mk s ⟶ testOver s S :=
  Over.homMk r.left (by
    change r.left ≫ S.hom ≫ s = s
    rw [← Category.assoc, Over.w r]
    exact Category.id_comp _)

private abbrev curveMap (S : Over (Spec (CommRingCat.of K))) :=
  (parameterTests X a).map (toGeometric s S)

private lemma cartesian (S : Over (Spec (CommRingCat.of K))) :
    IsPullback (testCurve X A (testOver s S)).hom (curveMap X a s S).left S.hom
      (testCurve X A (Over.mk s)).hom :=
  (family_isPullback X ((Over.map A.hom).map (toGeometric s S))).flip

private def curveIso (S : Over (Spec (CommRingCat.of K))) :
    Over.mk (curveMap X a s S).left ≅ family (testCurve X A (Over.mk s)) S :=
  Over.isoMk (cartesian X a s S).isoPullback (cartesian X a s S).isoPullback_hom_snd

private lemma curveIso_atPoint (r : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ S) :
    ((parameterTests X a).map (atPoint s r)).left ≫ (curveIso X a s S).hom.left =
      (parameterFiber (testCurve X A (Over.mk s)) r).left := by
  change _ ≫ (cartesian X a s S).isoPullback.hom = pullback.lift _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst]
    exact (family_isPullback X ((Over.map A.hom).map (atPoint s r))).w
  · rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd]
    have hr : atPoint s r ≫ toGeometric s S = 𝟙 _ := Over.OverMorphism.ext (Over.w r)
    rw [curveMap, ← Over.comp_left, ← Functor.map_comp, hr, CategoryTheory.Functor.map_id, Over.id_left]
    rfl

private abbrev objects (T : Over A.left) :=
  FppfTorsor.Fiber J.toGrp ((parameterTests X a).obj T)

private abbrev families (S : Over (Spec (CommRingCat.of K))) :=
  FppfTorsor.Fiber (testCentralizer X J a (Over.mk s)).toGrp
    (family (testCurve X A (Over.mk s)) S)

/-- Rewrite a family on `S ×[K] Xₛ` as a torsor for the parameter on `S ×[B] X`. -/
private abbrev viewFamily (S : Over (Spec (CommRingCat.of K))) :
    families X J a s S ⥤ objects X J a (testOver s S) :=
  view J.toGrp (curveMap X a s S) (curveIso X a s S)

private abbrev specialize {T : Over A.left} (r : Over.mk s ⟶ T) :=
  FppfTorsor.reindex J.toGrp ((parameterTests X a).map r)

private def specializeIso (r : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ S)
    (P : families X J a s S) :
    (specialize X J a s (atPoint s r)).obj ((viewFamily X J a s S).obj P) ≅
      (picardFiber (testCurve X A (Over.mk s)) (testCentralizer X J a (Over.mk s)) r).obj P :=
  view_iso J.toGrp (curveMap X a s S) (curveIso X a s S)
    ((parameterTests X a).map (atPoint s r)) (parameterFiber (testCurve X A (Over.mk s)) r)
    (curveIso_atPoint X a s r) P

section Frames
open FppfTorsor
variable {X J a x} {T T' T₀ : Over A.left}

private abbrev unframed (f : T' ⟶ T) (P : objects X J a T) :=
  (reindex J.toGrp ((parameterTests X a).map f)).obj P

private abbrev proj (f : T' ⟶ T) (P : objects X J a T) :=
  FppfTorsor.projection J.toGrp ((parameterTests X a).map f) P

/-- A frame over an iterated restriction agrees with a frame on the direct
restriction if they have equal projections to the original torsor. -/
private lemma framed_comp {Y : Scheme.{u}} (G : GroupScheme Y) {U V W : Over Y}
    {M : Over U.left} {N : Over V.left} (P : Fiber G W)
    (f : U ⟶ V) (F : V ⟶ W) (d : U ⟶ W) (hd : d = f ≫ F)
    (i : M.left ⟶ N.left) (hi : i ≫ N.hom = M.hom ≫ f.left)
    (q : N ⟶ ((reindex G F).obj P).X) (v : M ⟶ ((reindex G d).obj P).X)
    (hv : i ≫ q.left ≫ FppfTorsor.projection G F P = v.left ≫ FppfTorsor.projection G d P) :
    IsIsomorphic (FramedTorsor.restrictObj G f i hi ⟨(reindex G F).obj P, q⟩)
      (show FramedTorsor.Fiber G U M from ⟨(reindex G d).obj P, v⟩) := by
  subst d
  apply Groupoid.isIsomorphic_iff_nonempty_hom.mpr
  refine ⟨⟨reindexCompHom G f F P, ?_⟩⟩
  apply FramedTorsor.frame_ext G (f ≫ F) (P := P)
  rw [Over.comp_left, Category.assoc, reindexComp_projection]
  exact (FramedTorsor.restrictObj_projection_assoc G f i hi
    ⟨(reindex G F).obj P, q⟩ (FppfTorsor.projection G F P)).trans hv

private abbrev frameScheme (x : A ⟶ X) (P : objects X J a T) :=
  (P.pullback (markAt X x T).hom).X

/-- The single family with its tautological frame realizes every framed
restriction of `P` by a lift of the given test. -/
private theorem tautological (x : A ⟶ X) (P : objects X J a T) :
    let W := frameScheme x P
    let V := (Over.map T.hom).obj W
    let g : V ⟶ T := testProjection T W
    ∃ R : rigidifiedFiber X J a x V, ∀ {T₀ : Over A.left} (r : T₀ ⟶ T)
      (L : rigidifiedFiber X J a x T₀), (L.torsor ⟶ unframed r P) →
      ∃ k : T₀ ⟶ V, k ≫ g = r ∧ IsIsomorphic ((rigidifiedRestrict X J a x k).obj R) L := by
  intro W V g
  let z : W.left ⟶ P.X.left := pullback.fst P.X.hom (markAt X x T).hom
  have hz : z ≫ P.X.hom = (markAt X x V).hom ≫ ((parameterTests X a).map g).left :=
    pullback.condition.trans (testMark_natural X a x g)
  let q : markAt X x V ⟶ (unframed g P).X :=
    Over.homMk (pullback.lift z (markAt X x V).hom hz) (by
      exact pullback.lift_snd _ _ _)
  have hq : q.left ≫ proj g P = z := pullback.lift_fst _ _ _
  refine ⟨⟨unframed g P, q⟩, ?_⟩
  intro T₀ r L e
  let v : markAt X x T₀ ⟶ (unframed r P).X := L.frame ≫ e.iso.hom
  have hv : (v.left ≫ proj r P) ≫ P.X.hom = r.left ≫ (markAt X x T).hom := by
    rw [Category.assoc, testMark_natural X a x r]
    rw [show proj r P ≫ P.X.hom = (unframed r P).X.hom ≫ ((parameterTests X a).map r).left
        from pullback.condition, ← Category.assoc, Over.w]
  let b : T₀.left ⟶ W.left := pullback.lift _ _ hv
  have hb : b ≫ W.hom = r.left := pullback.lift_snd _ _ _
  let k : T₀ ⟶ V := Over.homMk b (by
    change b ≫ W.hom ≫ T.hom = _
    rw [← Category.assoc, hb, Over.w])
  have hk : k ≫ g = r := Over.OverMorphism.ext hb
  have hv' : k.left ≫ q.left ≫ proj g P = v.left ≫ proj r P := by
    rw [hq]
    exact pullback.lift_fst _ _ _
  refine ⟨k, hk, ?_⟩
  obtain ⟨d⟩ := framed_comp J.toGrp (M := markAt X x T₀) (N := markAt X x V) P
    ((parameterTests X a).map k) ((parameterTests X a).map g) ((parameterTests X a).map r)
    (by rw [← hk, Functor.map_comp]) k.left (testMark_natural X a x k) q v hv'
  exact ⟨d ≪≫ ((Groupoid.isoEquivHom _ _).symm (show L ⟶
    (show rigidifiedFiber X J a x T₀ from ⟨unframed r P, v⟩) from ⟨e, rfl⟩)).symm⟩

end Frames

variable {X J a x} (E : RigidifiedRepresentation X J a x) {s}

private lemma classified {T : Over A.left} (b : T.left ⟶ Spec (CommRingCat.of K))
    (hb : b ≫ s = T.hom) (p : T ⟶ E.group.X) (R : rigidifiedFiber X J a x (Over.mk s))
    (k : Over.mk s ⟶ T) (hk : k.left ≫ b = 𝟙 _) (hp : k ≫ p = E.point R) :
    E.component R = ConnectedComponents.mk
      (pullback.lift b p.left (hb.trans (Over.w p).symm) (k.left (IsLocalRing.closedPoint K))) := by
  have h : k.left ≫ pullback.lift b p.left (hb.trans (Over.w p).symm) =
      pullback.lift (𝟙 _) (E.point R).left (by simp) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hk]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Over.comp_left, hp]
  unfold component
  rw [← h]
  rfl

private theorem component_of_family [GeometricallyConnected (markedGroup X J a x).X.hom]
    {T : Over A.left} [ConnectedSpace T.left] (b : T.left ⟶ Spec (CommRingCat.of K))
    (hb : b ≫ s = T.hom) (P : objects X J a T)
    (r t : Over.mk s ⟶ T) (hr : r.left ≫ b = 𝟙 _) (ht : t.left ≫ b = 𝟙 _)
    (R L : rigidifiedFiber X J a x (Over.mk s))
    (i : R.torsor ⟶ unframed r P) (j : L.torsor ⟶ unframed t P) :
    E.component R = E.component L := by
  let W := frameScheme x P
  let V := (Over.map T.hom).obj W
  let g : V ⟶ T := testProjection T W
  have : GeometricallyConnected ((baseChange (markAt X x T).hom).obj
      ((baseChange ((parameterTests X a).obj T).hom).obj J.toGrp)).X.hom :=
    mark_connected X J a x T
  have : ConnectedSpace (markAt X x T).left := inferInstanceAs (ConnectedSpace T.left)
  have : ConnectedSpace V.left := torsor_connected (P.pullback (markAt X x T).hom)
  obtain ⟨Z, hZ⟩ := tautological x P
  obtain ⟨k, hk, ek⟩ := hZ r R i
  obtain ⟨l, hl, el⟩ := hZ t L j
  have h : (g.left ≫ b) ≫ s = V.hom := by rw [Category.assoc, hb, Over.w]
  have hk' : k.left ≫ g.left ≫ b = 𝟙 _ := by rw [← Category.assoc, ← Over.comp_left, hk, hr]
  have hl' : l.left ≫ g.left ≫ b = 𝟙 _ := by rw [← Category.assoc, ← Over.comp_left, hl, ht]
  have pk : k ≫ E.point Z = E.point R := (E.point_natural k Z).symm.trans
    ((E.point_eq_iff _ _).mpr ek)
  have pl : l ≫ E.point Z = E.point L := (E.point_natural l Z).symm.trans
    ((E.point_eq_iff _ _).mpr el)
  rw [E.classified _ h _ R k hk' pk, E.classified _ h _ L l hl' pl]
  let f := pullback.lift (g.left ≫ b) (E.point Z).left (h.trans (Over.w _).symm)
  exact congrArg f.continuous.connectedComponentsMap (Subsingleton.elim
    (ConnectedComponents.mk (k.left (IsLocalRing.closedPoint K)))
    (ConnectedComponents.mk (l.left (IsLocalRing.closedPoint K))))

section Descent
variable [GeometricallyConnected (markedGroup X J a x).X.hom]

private theorem component_of_iso (R L : rigidifiedFiber X J a x (Over.mk s))
    (e : R.torsor ⟶ L.torsor) : E.component R = E.component L := by
  have : ConnectedSpace (Over.mk s).left := inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of K)))
  have h : L.torsor ⟶ unframed (𝟙 (Over.mk s)) L.torsor := by
    unfold unframed
    rw [CategoryTheory.Functor.map_id]
    exact (FppfTorsor.reindexId J.toGrp _).inv.app L.torsor
  exact E.component_of_family (𝟙 _) (Category.id_comp s) L.torsor (𝟙 _) (𝟙 _)
    (Category.id_comp _) (Category.id_comp _) R L (e ≫ h) h

variable [IsAlgClosed K]

private def framed (x : A ⟶ X) (P : objects X J a (Over.mk s)) :
    rigidifiedFiber X J a x (Over.mk s) := by
  let Q := P.pullback (mark X (testProjection A (Over.mk s) ≫ x))
  let y := (Q.X.hom.surjective (IsLocalRing.closedPoint K)).choose
  exact ⟨P, (framingEquiv X J (testParameter X a (Over.mk s))
    (testProjection A (Over.mk s) ≫ x) P).symm (representative Q.X (.mk y))⟩

private theorem component_step (P Q : FppfTorsor (testCentralizer X J a (Over.mk s)).toGrp)
    (h : PicardStep (testCurve X A (Over.mk s)) (testCentralizer X J a (Over.mk s)) P Q) :
    E.component (framed x P) = E.component (framed x Q) := by
  cases h with
  | iso e => exact E.component_of_iso _ _ e.hom
  | @family S hS r t D =>
    have : ConnectedSpace (testOver s S).left := hS
    exact E.component_of_family S.hom rfl ((viewFamily X J a s S).obj D)
      (atPoint s r) (atPoint s t) (Over.w r) (Over.w t) _ _
      (specializeIso X J a s r D).inv (specializeIso X J a s t D).inv

private def toComponent (s : Spec (CommRingCat.of K) ⟶ A.left) :
    picardComponents (testCurve X A (Over.mk s)) (testCentralizer X J a (Over.mk s)) →
      _root_.ConnectedComponents (pullback s E.group.X.hom : Scheme) :=
  Quot.lift (fun P => E.component (framed x P)) E.component_step

private theorem toComponent_class (R : rigidifiedFiber X J a x (Over.mk s)) :
    E.toComponent s (picardClass (testCurve X A (Over.mk s))
      (testCentralizer X J a (Over.mk s)) R.torsor) = E.component R :=
  E.component_of_iso (framed x R.torsor) R (𝟙 R.torsor)

end Descent

/-- A morphism to the representing scheme on a connected test gives a
single unframed family in the sense of `PicardStep`. -/
private theorem class_of_test [ConnectedSpace S.left] (p : testOver s S ⟶ E.group.X)
    (r t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ S)
    (R L : rigidifiedFiber X J a x (Over.mk s))
    (hr : atPoint s r ≫ p = E.point R) (ht : atPoint s t ≫ p = E.point L) :
    picardClass (testCurve X A (Over.mk s)) (testCentralizer X J a (Over.mk s)) R.torsor =
      picardClass (testCurve X A (Over.mk s)) (testCentralizer X J a (Over.mk s)) L.torsor := by
  obtain ⟨Z, hZ⟩ := E.point_surjective _ p
  obtain ⟨Q, ⟨e⟩⟩ := view_surj J.toGrp (curveMap X a s S) (curveIso X a s S) Z.torsor
  have h (u : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ S)
      (M : rigidifiedFiber X J a x (Over.mk s)) (hu : atPoint s u ≫ p = E.point M) :
      (picardFiber (testCurve X A (Over.mk s)) (testCentralizer X J a (Over.mk s)) u).obj Q ≅
        M.torsor := by
    have hM : IsIsomorphic ((rigidifiedRestrict X J a x (atPoint s u)).obj Z) M :=
      (E.point_eq_iff _ _).mp (by rw [point_natural, hZ, hu])
    let d := hM.some
    exact (specializeIso X J a s u Q).symm ≪≫
      (specialize X J a s (atPoint s u)).mapIso e ≪≫
        (Groupoid.isoEquivHom _ _).symm d.hom.torsorMap
  let Y := testCurve X A (Over.mk s)
  let H := testCentralizer X J a (Over.mk s)
  exact (picardClass_iso Y H (h r R hr)).symm.trans
    ((picardClass_family Y H r t Q).trans (picardClass_iso Y H (h t L ht)))

private lemma through_component (Y : Over (Spec (CommRingCat.of K)))
    [LocallyOfFiniteType Y.hom] (r t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ Y)
    (h : ConnectedComponents.mk (r.left (IsLocalRing.closedPoint K)) =
        ConnectedComponents.mk (t.left (IsLocalRing.closedPoint K))) :
    ∃ S : Over (Spec (CommRingCat.of K)), ConnectedSpace S.left ∧
      ∃ (q : S ⟶ Y) (u v : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ S),
        u ≫ q = r ∧ v ≫ q = t := by
  let : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  let c := ConnectedComponents.mk (t.left (IsLocalRing.closedPoint K))
  let i := componentι Y.left c
  let S := Over.mk (i ≫ Y.hom)
  let q : S ⟶ Y := Over.homMk i rfl
  have lift (z : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ Y)
      (hz : ConnectedComponents.mk (z.left (IsLocalRing.closedPoint K)) = c) :
      ∃ u : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ S, u ≫ q = z := by
    have H : Set.range z.left ⊆ Set.range i := by
      rw [show i = (componentOpen Y.left c).ι from rfl, Scheme.Opens.range_ι]
      rintro _ ⟨w, rfl⟩
      have hw : w = IsLocalRing.closedPoint K :=
        @Subsingleton.elim (Spec (CommRingCat.of K)) _ _ _
      rw [hw]
      exact (mem_componentOpen c _).mpr hz
    let d := IsOpenImmersion.lift i z.left H
    have hd : d ≫ i = z.left := IsOpenImmersion.lift_fac i z.left H
    refine ⟨Over.homMk d ?_, Over.OverMorphism.ext hd⟩
    change d ≫ i ≫ Y.hom = _
    rw [← Category.assoc, hd, Over.w]
  obtain ⟨u, hu⟩ := lift r h
  obtain ⟨v, hv⟩ := lift t rfl
  exact ⟨S, inferInstanceAs (ConnectedSpace (componentScheme Y.left c)), q, u, v, hu, hv⟩

private abbrev geometricFiber (s : Spec (CommRingCat.of K) ⟶ A.left) : Over (Spec (CommRingCat.of K)) :=
  Over.mk (pullback.fst s E.group.X.hom)

private def geometricPoint (R : rigidifiedFiber X J a x (Over.mk s)) :
    Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ E.geometricFiber s :=
  Over.homMk (pullback.lift (𝟙 _) (E.point R).left (by simp)) (pullback.lift_fst _ _ _)

private lemma class_of_component (R L : rigidifiedFiber X J a x (Over.mk s))
    (h : E.component R = E.component L) :
    picardClass (testCurve X A (Over.mk s)) (testCentralizer X J a (Over.mk s)) R.torsor =
      picardClass (testCurve X A (Over.mk s)) (testCentralizer X J a (Over.mk s)) L.torsor := by
  have : LocallyOfFiniteType (E.geometricFiber s).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst s E.group.X.hom))
  obtain ⟨S, hS, q, r, t, hr, ht⟩ := through_component (E.geometricFiber s)
    (E.geometricPoint R) (E.geometricPoint L) h
  let p : testOver s S ⟶ E.group.X := Over.homMk (q.left ≫ pullback.snd s E.group.X.hom) (by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ s) (Over.w q))
  have H (u : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ S)
      (M : rigidifiedFiber X J a x (Over.mk s)) (hu : u ≫ q = E.geometricPoint M) :
      atPoint s u ≫ p = E.point M := by
    apply Over.OverMorphism.ext
    change u.left ≫ q.left ≫ pullback.snd s E.group.X.hom = _
    rw [← Category.assoc, ← Over.comp_left, hu]
    exact pullback.lift_snd _ _ _
  exact E.class_of_test p r t R L (H r R hr) (H t L ht)

private theorem component_surjective [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ A.left) :
    Function.Surjective (E.component (s := s)) := by
  have : LocallyOfFiniteType (E.geometricFiber s).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst s E.group.X.hom))
  intro c
  obtain ⟨r, hr⟩ := sectionComponent_surjective (E.geometricFiber s) c
  have hf : r.left ≫ pullback.fst s E.group.X.hom = 𝟙 _ := Over.w r
  let p : Over.mk s ⟶ E.group.X := Over.homMk (r.left ≫ pullback.snd s E.group.X.hom) (by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hf]
    exact Category.id_comp s)
  obtain ⟨R, hR⟩ := E.point_surjective _ p
  have e : (E.geometricPoint R).left = r.left := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans hf.symm
    · exact (pullback.lift_snd _ _ _).trans (congrArg (fun z => z.left) hR)
  refine ⟨R, ?_⟩
  change ConnectedComponents.mk ((E.geometricPoint R).left (IsLocalRing.closedPoint K)) = c
  rw [e]
  exact hr

private theorem bijective [GeometricallyConnected (markedGroup X J a x).X.hom]
    [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ A.left) :
    Function.Bijective (E.toComponent s) := by
  let Y := testCurve X A (Over.mk s)
  let H := testCentralizer X J a (Over.mk s)
  constructor
  · intro c d
    obtain ⟨P, rfl⟩ := picardClass_surjective Y H c
    obtain ⟨Q, rfl⟩ := picardClass_surjective Y H d
    intro h
    exact E.class_of_component (framed (J := J) (a := a) (s := s) x P)
      (framed (J := J) (a := a) (s := s) x Q) h
  · intro c
    obtain ⟨R, rfl⟩ := E.component_surjective s c
    exact ⟨picardClass Y H R.torsor, E.toComponent_class R⟩

end RigidifiedRepresentation

/-- Forgetting the framing identifies geometric connected components with
unframed torsor classes under connected families. -/
theorem rigidifiedComponents : RigidifiedComponentsStatement.{u} := by
  intro B X A C J _ a x _ E K _ _ s
  let e := Equiv.ofBijective (E.toComponent s) (E.bijective s)
  refine ⟨e.symm, fun R => ?_⟩
  exact e.symm_apply_eq.mpr (E.toComponent_class R).symm

end Langlands.Ngo.Hitchin
