import Langlands.GroupScheme.TorsorPatchRefinement

/-! # Viewing a torsor patch over the original base -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.Patch.BaseChange

variable {S T : Scheme.{u}} (G : GroupScheme S) (b : T ⟶ S)
  {U D K : Over T} (i : K ⟶ U) (j : K ⟶ D)

/-- The comparison between the iterated and direct groups on a piece. -/
abbrev group (U : Over T) := Descent.pullbackComparison b U.hom (U.hom ≫ b) rfl G

/-- Regard the same torsor as a torsor under the direct pullback of `G`. -/
abbrev viewLeg (U : Over T) : Fiber ((baseChange b).obj G) U ⥤ Fiber G ((Over.map b).obj U) :=
  changeGroupFunctor (group G b U)

@[reassoc] private lemma group_map_fst {A B : GroupScheme U.left} (a : A ⟶ B) :
    ((baseChange i.left).map a).hom.hom.left ≫ Limits.pullback.fst B.X.hom i.left =
      Limits.pullback.fst A.X.hom i.left ≫ a.hom.hom.left :=
  Limits.pullback.lift_fst _ _ _

lemma group_square :
    (baseChange i.left).mapIso (group G b U) ≪≫ groupComparison G ((Over.map b).map i) =
      groupComparison ((baseChange b).obj G) i ≪≫ group G b K := by
  apply Iso.ext
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · simp only [groupComparison, group, Iso.trans_hom, Functor.mapIso_hom, Grp.comp_hom_hom,
      Over.comp_left, Over.map_map_left, Over.map_obj_hom, Category.assoc,
      Descent.pullbackComparison_hom_fst,
      Descent.pullbackComparison_hom_fst_assoc]
    rw [group_map_fst_assoc i, Descent.pullbackComparison_hom_fst]
  · exact (Over.w _).trans (Over.w _).symm

private lemma pull_smul {A B : GroupScheme U.left} (e : A ≅ B) (P : FppfTorsor A)
    {W : Over K.left} (g : W ⟶ ((baseChange i.left).obj B).X)
    (x : W ⟶ ((P.changeGroup e).pullback i.left).X) :
    g • x = (g ≫ ((baseChange i.left).mapIso e).inv.hom.hom) •
      (show W ⟶ (P.pullback i.left).X from x) := by
  have h := (P.changeGroupPullback e i.left).equivariant g x
  rw [changeGroup_smul] at h
  change (g • x) ≫ 𝟙 ((P.changeGroup e).pullback i.left).X =
    (g ≫ ((baseChange i.left).mapIso e).inv.hom.hom) •
      ((show W ⟶ (P.pullback i.left).X from x) ≫ 𝟙 (P.pullback i.left).X) at h
  rw [Category.comp_id, Category.comp_id] at h
  exact h

private lemma square_smul {A B : GroupScheme U.left} {C D' : GroupScheme K.left}
    (e : A ≅ B) (d : (baseChange i.left).obj B ≅ D')
    (t : (baseChange i.left).obj A ≅ C) (k : C ≅ D')
    (h : (baseChange i.left).mapIso e ≪≫ d = t ≪≫ k)
    (P : FppfTorsor A) {W : Over K.left} (g : W ⟶ D'.X)
    (x : W ⟶ (((P.changeGroup e).pullback i.left).changeGroup d).X) :
    g • x = (g ≫ k.inv.hom.hom) •
      (show W ⟶ ((P.pullback i.left).changeGroup t).X from x) := by
  have he : d.inv.hom.hom ≫ ((baseChange i.left).mapIso e).inv.hom.hom =
      k.inv.hom.hom ≫ t.inv.hom.hom := congrArg (fun v => v.inv.hom.hom) h
  refine (((P.changeGroup e).pullback i.left).changeGroup_smul d g x).trans ?_
  refine (pull_smul i e P _ _).trans ?_
  refine Eq.trans ?_ ((P.pullback i.left).changeGroup_smul t (g ≫ k.inv.hom.hom) x).symm
  rw [Category.assoc, he, Category.assoc]

private lemma leg_smul (P : Fiber ((baseChange b).obj G) U) {W : Over K.left}
    (g : W ⟶ ((baseChange (K.hom ≫ b)).obj G).X)
    (x : W ⟶ ((reindex G ((Over.map b).map i)).obj ((viewLeg G b U).obj P)).X) :
    g • x = (g ≫ (group G b K).inv.hom.hom) •
      (show W ⟶ ((reindex ((baseChange b).obj G) i).obj P).X from x) := by
  exact square_smul i (group G b U) (groupComparison G ((Over.map b).map i))
    (groupComparison ((baseChange b).obj G) i) (group G b K) (group_square G b i) P g x

/-- Changing the interpretation of the base preserves the underlying overlap
isomorphism in both directions. -/
def overlapEquiv (P : Fiber ((baseChange b).obj G) U) (Q : Fiber ((baseChange b).obj G) D) :
    ((reindex ((baseChange b).obj G) i).obj P ⟶ (reindex ((baseChange b).obj G) j).obj Q) ≃
    ((reindex G ((Over.map b).map i)).obj ((viewLeg G b U).obj P) ⟶
      (reindex G ((Over.map b).map j)).obj ((viewLeg G b D).obj Q)) where
  toFun a := ⟨a.iso, by
    intro W g x
    rw [leg_smul G b i P, leg_smul G b j Q]
    exact a.equivariant _ _⟩
  invFun a := ⟨a.iso, by
    intro W g x
    have h := a.equivariant (g ≫ (group G b K).hom.hom.hom) x
    have e : (group G b K).hom.hom.hom ≫ (group G b K).inv.hom.hom = 𝟙 _ :=
      ((Grp.forget (Over K.left)).mapIso (group G b K)).hom_inv_id
    rw [leg_smul G b i P, leg_smul G b j Q, Category.assoc, e, Category.comp_id] at h
    exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Change from the base `T` with group `G_T` to the same span over `S` with group `G`. -/
def view : Patch ((baseChange b).obj G) i j ⥤
    Patch G ((Over.map b).map i) ((Over.map b).map j) where
  obj A := ⟨(viewLeg G b U).obj A.P, (viewLeg G b D).obj A.Q,
    overlapEquiv G b i j A.P A.Q A.e⟩
  map {_ _} v := ⟨(viewLeg G b U).map v.f, (viewLeg G b D).map v.g, by
    apply FppfTorsor.Hom.ext
    exact congrArg (fun h => h.iso) v.comm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance view_isEquivalence : (view G b i j).IsEquivalence where
  faithful := by
    constructor
    intro A B v w h
    exact Hom.ext ((viewLeg G b U).map_injective (congrArg Hom.f h))
      ((viewLeg G b D).map_injective (congrArg Hom.g h))
  full := by
    constructor
    intro A B v
    obtain ⟨f, hf⟩ := (viewLeg G b U).map_surjective (X := A.P) (Y := B.P) v.f
    obtain ⟨g, hg⟩ := (viewLeg G b D).map_surjective (X := A.Q) (Y := B.Q) v.g
    refine ⟨⟨f, g, ?_⟩, Hom.ext hf hg⟩
    have h := v.comm
    rw [← hf, ← hg] at h
    apply FppfTorsor.Hom.ext
    exact congrArg (fun a => a.iso) h
  essSurj := by
    constructor
    intro B
    obtain ⟨P, ⟨f⟩⟩ := Functor.EssSurj.mem_essImage (viewLeg G b U) B.P
    obtain ⟨Q, ⟨g⟩⟩ := Functor.EssSurj.mem_essImage (viewLeg G b D) B.Q
    let F := reindex G ((Over.map b).map i)
    let H := reindex G ((Over.map b).map j)
    let e := F.map f.hom ≫ B.e ≫ H.map g.inv
    let A : Patch ((baseChange b).obj G) i j := ⟨P, Q, (overlapEquiv G b i j P Q).symm e⟩
    let v : (view G b i j).obj A ⟶ B := ⟨f.hom, g.hom, by
      change F.map f.hom ≫ B.e = overlapEquiv G b i j P Q ((overlapEquiv G b i j P Q).symm e) ≫
        H.map g.hom
      rw [Equiv.apply_symm_apply]
      dsimp only [e]
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, g.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.comp_id]⟩
    exact ⟨A, ⟨(Groupoid.isoEquivHom _ _).symm v⟩⟩

/-- The direct pullback comparison on a piece. -/
def comparison (U : Over T) :
    pullbackFunctor G b ⋙ pullbackFunctor ((baseChange b).obj G) U.hom ⋙ viewLeg G b U ≅
      pullbackFunctor G ((Over.map b).obj U).hom :=
  pullbackComparisonNatIso b U.hom G (U.hom ≫ b) rfl

@[reassoc] lemma comparison_fst (U : Over T) (P : FppfTorsor G) :
    ((comparison G b U).hom.app P).iso.hom.left ≫ Limits.pullback.fst P.X.hom (U.hom ≫ b) =
      Limits.pullback.fst (P.pullback b).X.hom U.hom ≫ Limits.pullback.fst P.X.hom b :=
  P.pullbackComparison_hom_fst b U.hom (U.hom ≫ b) rfl

private lemma map_comparison (P : FppfTorsor G) :
    ((reindex G ((Over.map b).map i)).map ((comparison G b U).hom.app P)).iso.hom.left ≫
      projection G ((Over.map b).map i) (P.pullback ((Over.map b).obj U).hom) ≫
        Limits.pullback.fst P.X.hom ((Over.map b).obj U).hom =
    projection ((baseChange b).obj G) i ((P.pullback b).pullback U.hom) ≫
      Limits.pullback.fst (P.pullback b).X.hom U.hom ≫ Limits.pullback.fst P.X.hom b :=
  (reindex_map_projection_assoc G ((Over.map b).map i) ((comparison G b U).hom.app P)
    (Limits.pullback.fst P.X.hom (U.hom ≫ b))).trans
    (congrArg (projection ((baseChange b).obj G) i ((P.pullback b).pullback U.hom) ≫ ·)
      (comparison_fst G b U P))

private lemma ext_global {D' K' : Over S} (j' : K' ⟶ D') (P : FppfTorsor G) {Y : Fiber G K'}
    {a c : Y ⟶ (reindex G j').obj (P.pullback D'.hom)}
    (h : a.iso.hom.left ≫ projection G j' (P.pullback D'.hom) ≫
         Limits.pullback.fst P.X.hom D'.hom =
       c.iso.hom.left ≫ projection G j' (P.pullback D'.hom) ≫
         Limits.pullback.fst P.X.hom D'.hom) : a = c := by
  apply hom_ext_projection G j'
  apply Limits.pullback.hom_ext
  · simpa only [Category.assoc] using h
  · have e : projection G j' (P.pullback D'.hom) ≫ Limits.pullback.snd P.X.hom D'.hom =
        ((reindex G j').obj (P.pullback D'.hom)).X.hom ≫ j'.left :=
      Limits.pullback.condition
    rw [Category.assoc, Category.assoc, e, ← Category.assoc, ← Category.assoc,
      Over.w, Over.w]

/-- The piecewise comparison from iterated restriction to direct restriction. -/
def restrictHom (P : FppfTorsor G) :
    (view G b i j).obj ((restrictPatch ((baseChange b).obj G) i j).obj (P.pullback b)) ⟶
      (restrictPatch G ((Over.map b).map i) ((Over.map b).map j)).obj P where
  f := (comparison G b U).hom.app P
  g := (comparison G b D).hom.app P
  comm := by
    apply ext_global G ((Over.map b).map j) P
    change (((reindex G ((Over.map b).map i)).map ((comparison G b U).hom.app P)).iso.hom.left ≫
        ((restrictPatch G ((Over.map b).map i) ((Over.map b).map j)).obj P).e.iso.hom.left) ≫ _ =
      (((restrictPatch ((baseChange b).obj G) i j).obj (P.pullback b)).e.iso.hom.left ≫
        ((reindex G ((Over.map b).map j)).map ((comparison G b D).hom.app P)).iso.hom.left) ≫ _
    rw [Category.assoc, restrictPatch_e_fst, map_comparison, Category.assoc, map_comparison]
    exact (restrictPatch_e_fst_assoc i j (P.pullback b) (Limits.pullback.fst P.X.hom b)).symm

/-- Changing base and restricting to a span agrees with restriction to the
composite span. No cartesian hypothesis on the pieces is needed. -/
def restrictIso :
    pullbackFunctor G b ⋙ restrictPatch ((baseChange b).obj G) i j ⋙ view G b i j ≅
      restrictPatch G ((Over.map b).map i) ((Over.map b).map j) :=
  NatIso.ofComponents (fun P => (Groupoid.isoEquivHom _ _).symm (restrictHom G b i j P))
    (fun v => Hom.ext ((comparison G b U).hom.naturality v)
      ((comparison G b D).hom.naturality v))

end Langlands.GroupScheme.FppfTorsor.Patch.BaseChange
