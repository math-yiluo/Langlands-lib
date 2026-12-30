import Langlands.Ngo.Hitchin.HiggsStack

/-! # Full subgroupoids defined by a condition on Higgs pairs -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
open CategoryTheory CategoryTheory.Bicategory Opposite
universe u v u' v'

namespace Langlands.Ngo.Hitchin

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v',u'})

/-- A condition on objects in families, preserved by restriction. -/
structure FamilyCondition where
  holds (S : Cᵒᵖ) : F.obj (.mk S) → Prop
  restrict {S T : Cᵒᵖ} (f : S ⟶ T) {M : F.obj (.mk S)} :
    holds S M → holds T ((F.map f.toLoc).toFunctor.obj M)

namespace FamilyCondition
variable {F} (P : FamilyCondition F)

/-- The condition only cuts down objects. -/
abbrev Fiber (S : Cᵒᵖ) :=
  InducedCategory (F.obj (.mk S)) (fun M : Subtype (P.holds S) => M.val)

abbrev forget (S : Cᵒᵖ) : P.Fiber S ⥤ F.obj (.mk S) := inducedFunctor _

def pull {S T : Cᵒᵖ} (f : S ⟶ T) : P.Fiber S ⥤ P.Fiber T where
  obj M := ⟨_, P.restrict f M.property⟩
  map e := InducedCategory.homMk ((F.map f.toLoc).toFunctor.map e.hom)
  map_id M := InducedCategory.hom_ext ((F.map f.toLoc).toFunctor.map_id M.val)
  map_comp e d := InducedCategory.hom_ext ((F.map f.toLoc).toFunctor.map_comp e.hom d.hom)

def pullId (S : Cᵒᵖ) : P.pull (𝟙 S) ≅ 𝟭 (P.Fiber S) :=
  NatIso.ofComponents (fun M => InducedCategory.isoMk
    ((Cat.Hom.toNatIso (F.mapId (.mk S))).app M.val))
    (fun f => InducedCategory.hom_ext ((F.mapId (.mk S)).hom.toNatTrans.naturality f.hom))

def pullComp {S T U : Cᵒᵖ} (f : S ⟶ T) (g : T ⟶ U) :
    P.pull (f ≫ g) ≅ P.pull f ⋙ P.pull g :=
  NatIso.ofComponents (fun M => InducedCategory.isoMk
    ((Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)).app M.val))
    (fun e => InducedCategory.hom_ext ((F.mapComp f.toLoc g.toLoc).hom.toNatTrans.naturality e.hom))

private lemma eqToHom_hom {S : Cᵒᵖ} {x y : P.Fiber S} (h : x = y) :
    (eqToHom h).hom = eqToHom (congrArg (P.forget S).obj h) := by
  cases h
  rfl

/-- Restrict the structural isomorphisms of the ambient pseudofunctor. -/
def diagram : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v',u'} :=
  LocallyDiscrete.mkPseudofunctor
    (fun X => Cat.of (P.Fiber X))
    (fun f => (P.pull f).toCatHom)
    (fun X => Cat.Hom.isoMk (P.pullId X))
    (fun f g => Cat.Hom.isoMk (P.pullComp f g))
    (fun f g h => by
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext M
      apply InducedCategory.hom_ext
      dsimp [pull, pullId, pullComp, Cat.Hom.isoMk]
      rw [Cat.eqToHom_app, P.eqToHom_hom]
      simpa only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
        Cat.associator_hom_app, Cat.leftUnitor_hom_app, Cat.rightUnitor_hom_app,
        Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
        eqToIso.hom, PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app,
        Category.comp_id, Category.id_comp, InducedCategory.comp_hom,
        InducedCategory.homMk_hom, eqToHom_refl] using!
        congrArg (fun e => e.toNatTrans.app M.val) (F.map₂_associator f.toLoc g.toLoc h.toLoc).symm)
    (fun f => by
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext M
      apply InducedCategory.hom_ext
      dsimp [pull, pullId, pullComp, Cat.Hom.isoMk]
      rw [Cat.eqToHom_app, P.eqToHom_hom]
      simpa only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
        Cat.associator_hom_app, Cat.leftUnitor_hom_app, Cat.rightUnitor_hom_app,
        Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
        eqToIso.hom, PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app,
        Category.comp_id, Category.id_comp, InducedCategory.comp_hom,
        InducedCategory.homMk_hom, eqToHom_refl] using!
        congrArg (fun e => e.toNatTrans.app M.val) (F.map₂_left_unitor f.toLoc).symm)
    (fun f => by
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext M
      apply InducedCategory.hom_ext
      dsimp [pull, pullId, pullComp, Cat.Hom.isoMk]
      rw [Cat.eqToHom_app, P.eqToHom_hom]
      simpa only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
        Cat.associator_hom_app, Cat.leftUnitor_hom_app, Cat.rightUnitor_hom_app,
        Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
        eqToIso.hom, PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app,
        Category.comp_id, Category.id_comp, InducedCategory.comp_hom,
        InducedCategory.homMk_hom, eqToHom_refl] using!
        congrArg (fun e => e.toNatTrans.app M.val) (F.map₂_right_unitor f.toLoc).symm)

instance groupoid (S : LocallyDiscrete Cᵒᵖ) [IsGroupoid (F.obj S)] :
    IsGroupoid (P.diagram.obj S) := by
  rcases S with ⟨S⟩
  change IsGroupoid (P.Fiber S)
  exact isGroupoid_of_reflects_iso (P.forget S)

/-- The inclusion into the unrestricted families. -/
def inclusion : Pseudofunctor.StrongTrans P.diagram F where
  app S := (P.forget S.as).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality {a b} {f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    simp
  naturality_id X := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext M
    dsimp [diagram, pull, pullId, Cat.Hom.isoMk, forget]
    simp
  naturality_comp {a b c} f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext M
    dsimp [diagram, pull, pullComp, Cat.Hom.isoMk, forget]
    simp
    rfl

section Descent
open Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat
variable {S : C} {ι : Type*} {X : ι → C} (f : ∀ i, X i ⟶ S)

private lemma forget_mapComp_hom {U V W : LocallyDiscrete Cᵒᵖ}
    (i : U ⟶ V) (j : V ⟶ W) (k : U ⟶ W) (h : i ≫ j = k) (M : P.Fiber U.as) :
    (P.forget W.as).map ((P.diagram.mapComp' i j k h).hom.toNatTrans.app M) =
      (F.mapComp' i j k h).hom.toNatTrans.app M.val := by
  subst k
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

private lemma forget_mapComp_inv {U V W : LocallyDiscrete Cᵒᵖ}
    (i : U ⟶ V) (j : V ⟶ W) (k : U ⟶ W) (h : i ≫ j = k) (M : P.Fiber U.as) :
    (P.forget W.as).map ((P.diagram.mapComp' i j k h).inv.toNatTrans.app M) =
      (F.mapComp' i j k h).inv.toNatTrans.app M.val := by
  subst k
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

/-- View descent data in the full subcategories as ordinary descent data. -/
def forgetData : P.diagram.DescentData f ⥤ F.DescentData f where
  obj D := {
    obj i := (P.forget _).obj (D.obj i)
    hom Y q i j a b ha hb := (P.forget _).map (D.hom q a b ha hb)
    pullHom_hom Y' Y g q q' hq i j a b ha hb ga gb hga hgb := by
      have e := congrArg (P.forget (op Y')).map
        (D.pullHom_hom g q q' hq a b ha hb ga gb hga hgb)
      simp only [pullHom, _root_.CategoryTheory.Functor.map_comp] at e
      erw [P.forget_mapComp_hom a.op.toLoc g.op.toLoc ga.op.toLoc _ (D.obj i),
        P.forget_mapComp_inv b.op.toLoc g.op.toLoc gb.op.toLoc _ (D.obj j)] at e
      exact e
    hom_self Y q i a ha := congrArg (P.forget _).map (D.hom_self q a ha)
    hom_comp Y q i j k a b c ha hb hc := congrArg (P.forget _).map
      (D.hom_comp q a b c ha hb hc) }
  map {D D'} e := {
    hom i := (P.forget _).map (e.hom i)
    comm _ q _ _ a b ha hb := congrArg (P.forget _).map (e.comm q a b ha hb) }

def forgetDataFullyFaithful : (P.forgetData f).FullyFaithful where
  preimage e := {
    hom i := InducedCategory.homMk (e.hom i)
    comm _ q _ _ a b ha hb := InducedCategory.hom_ext (e.comm q a b ha hb) }
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Compatibility with descent data of a global object. -/
def forgetDataIso : P.diagram.toDescentData f ⋙ P.forgetData f ≅
    P.forget (op S) ⋙ F.toDescentData f :=
  NatIso.ofComponents (fun M => DescentData.isoMk (fun _ => Iso.refl _) (by
    intro Y q i j a b ha hb
    rw [Iso.refl_hom, Iso.refl_hom, _root_.CategoryTheory.Functor.map_id, _root_.CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
    change _ = (P.forget _).map ((DescentData.ofObj (F := P.diagram) (f := f) M).hom q a b ha hb)
    simp only [DescentData.ofObj, _root_.CategoryTheory.Functor.map_comp]
    erw [P.forget_mapComp_inv (f i).op.toLoc a.op.toLoc q.op.toLoc _ M,
      P.forget_mapComp_hom (f j).op.toLoc b.op.toLoc q.op.toLoc _ M]
    rfl)) (by
      intro M N e
      apply DescentData.hom_ext
      intro i
      simp only [DescentData.comp_hom, DescentData.isoMk_hom_hom, Iso.refl_hom,
        Category.id_comp, Category.comp_id]
      rfl)

theorem isEquivalence_toDescentData [he : (F.toDescentData f).IsEquivalence]
    (hl : ∀ M : F.obj (.mk (op S)),
      (∀ i, P.holds (op (X i)) ((F.map (f i).op.toLoc).toFunctor.obj M)) → P.holds (op S) M)
    (hi : ∀ (T : Cᵒᵖ) (M N : F.obj (.mk T)), (M ≅ N) → P.holds T N → P.holds T M) :
    (P.diagram.toDescentData f).IsEquivalence := by
  have := (P.forgetDataFullyFaithful f).faithful
  let g := (fullyFaithfulInducedFunctor (fun M : Subtype (P.holds (op S)) => M.val)).comp
    (Functor.FullyFaithful.ofFullyFaithful (F.toDescentData f))
  let m := Functor.FullyFaithful.ofCompFaithful (g.ofIso (P.forgetDataIso f).symm)
  refine ⟨m.faithful, m.full, ⟨?_⟩⟩
  intro D
  let M := (F.toDescentData f).objPreimage ((P.forgetData f).obj D)
  let e := (F.toDescentData f).objObjPreimageIso ((P.forgetData f).obj D)
  have hm : P.holds (op S) M := by
    apply hl M
    intro i
    let e' : ((F.toDescentData f).obj M).obj i ≅ ((P.forgetData f).obj D).obj i :=
      ⟨e.hom.hom i, e.inv.hom i,
        congrArg (fun x => x.hom i) e.hom_inv_id,
        congrArg (fun x => x.hom i) e.inv_hom_id⟩
    exact hi _ _ _ e' (D.obj i).property
  let M' : P.Fiber (op S) := ⟨M, hm⟩
  exact ⟨M', ⟨(P.forgetDataFullyFaithful f).preimageIso ((P.forgetDataIso f).app M' ≪≫ e)⟩⟩

/-- An isomorphism-invariant condition local for covering sieves defines a full substack. -/
theorem isStack (J : GrothendieckTopology C) [F.IsStack J]
    (hl : ∀ (S : C) (R : Sieve S), R ∈ J S → ∀ M : F.obj (.mk (op S)),
      (∀ {T : C} (i : T ⟶ S), R i → P.holds (op T) ((F.map i.op.toLoc).toFunctor.obj M)) →
      P.holds (op S) M)
    (hi : ∀ (T : Cᵒᵖ) (M N : F.obj (.mk T)), (M ≅ N) → P.holds T N → P.holds T M) :
    P.diagram.IsStack J := by
  apply IsStack.of_isStackFor
  intro S R hR
  have := (F.isStackFor' R hR).isEquivalence
  refine ⟨P.isEquivalence_toDescentData _ ?_ hi⟩
  intro M hM
  exact hl S R hR M (fun i hi => hM ⟨Over.mk i, hi⟩)

end Descent

end FamilyCondition
end Langlands.Ngo.Hitchin
