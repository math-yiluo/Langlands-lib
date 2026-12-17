import Langlands.GroupScheme.TorsorPatchBaseChange
import Langlands.GroupScheme.TorsorSectionRefinement

/-! # Change of base for patches with equivariant maps -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor

variable {S T : Scheme.{u}} (G : GroupScheme S) (Z : Over S) [ModObj G.X Z] (b : T ⟶ S)

attribute [local instance] TwistBaseChange.action

/-- Pullback of the torsor and of its map to the given target. -/
def QuotientObject.pullbackFunctor : QuotientObject G Z ⥤
    QuotientObject ((baseChange b).obj G) ((Over.pullback b).obj Z) where
  obj A := ⟨A.P.pullback b, A.a.pullback b⟩
  map {A B} v := ⟨(FppfTorsor.pullbackFunctor G b).map v.e, by
    exact congrArg EquivariantMap.hom
      ((B.a.pullback_precomp v.e b).symm.trans
        (congrArg (fun a => a.pullback b) (QuotientObject.precomp_eq v)))⟩
  map_id A := QuotientObject.Hom.ext ((FppfTorsor.pullbackFunctor G b).map_id A.P)
  map_comp v w := QuotientObject.Hom.ext ((FppfTorsor.pullbackFunctor G b).map_comp v.e w.e)

/-- Simultaneously transport the acting group and target by compatible isomorphisms. -/
def EquivariantMap.transportEquiv {H : GroupScheme S} {Y : Over S} [ModObj H.X Y]
    (e : G ≅ H) (t : Z ≅ Y)
    (h : ∀ (W : Over S) (g : W ⟶ H.X) (z : W ⟶ Z),
      ((g ≫ e.inv.hom.hom) • z) ≫ t.hom = g • (z ≫ t.hom)) (P : FppfTorsor G) :
    P.EquivariantMap Z ≃ (P.changeGroup e).EquivariantMap Y where
  toFun a := ⟨a.hom ≫ t.hom, by
    intro W g x
    rw [changeGroup_smul, ← Category.assoc, a.equivariant, h, Category.assoc]⟩
  invFun a := ⟨a.hom ≫ t.inv, by
    intro W g x
    apply (cancel_mono t.hom).mp
    have he : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ :=
      ((Grp.forget (Over S)).mapIso e).hom_inv_id
    have ha := a.equivariant (g ≫ e.hom.hom.hom) x
    rw [changeGroup_smul, Category.assoc, he, Category.comp_id] at ha
    have ht := h W (g ≫ e.hom.hom.hom) (x ≫ a.hom ≫ t.inv)
    rw [Category.assoc g, he, Category.comp_id, Category.assoc x, Category.assoc a.hom,
      t.inv_hom_id, Category.comp_id] at ht
    rw [ht, Category.assoc, Category.assoc, t.inv_hom_id, Category.comp_id]
    exact ha⟩
  left_inv a := EquivariantMap.ext (by
    change (a.hom ≫ t.hom) ≫ t.inv = a.hom
    simp)
  right_inv a := EquivariantMap.ext (by
    change (a.hom ≫ t.inv) ≫ t.hom = a.hom
    simp)

namespace Patch.BaseChange

variable {U D K : Over T} (i : K ⟶ U) (j : K ⟶ D)

/-- Reinterpret the section on a single piece using the comparison of the targets. -/
def legEquiv (U : Over T) (P : Fiber ((baseChange b).obj G) U) :
    P.EquivariantMap ((Over.pullback U.hom).obj ((Over.pullback b).obj Z)) ≃
      ((viewLeg G b U).obj P).EquivariantMap ((Over.pullback ((Over.map b).obj U).hom).obj Z) :=
  EquivariantMap.transportEquiv _ _ (group G b U)
    (QuotientObject.targetComparison Z b U.hom (U.hom ≫ b) rfl)
    (QuotientObject.targetComparison_smul G Z b U.hom (U.hom ≫ b) rfl) P

@[reassoc] lemma legEquiv_fst (U : Over T) (P : Fiber ((baseChange b).obj G) U)
    (a : P.EquivariantMap ((Over.pullback U.hom).obj ((Over.pullback b).obj Z))) :
    (legEquiv G Z b U P a).hom.left ≫ Limits.pullback.fst Z.hom ((Over.map b).obj U).hom =
      a.hom.left ≫ Limits.pullback.fst ((Over.pullback b).obj Z).hom U.hom ≫
        Limits.pullback.fst Z.hom b := by
  change (a.hom.left ≫ (QuotientObject.targetComparison Z b U.hom (U.hom ≫ b) rfl).hom.left) ≫
    Limits.pullback.fst Z.hom (U.hom ≫ b) = _
  rw [Category.assoc, QuotientObject.targetComparison_fst]

private lemma leg_w {H : GroupScheme T} {Y : Over T} [ModObj H.X Y] (P : Fiber H U)
    (a : P.EquivariantMap ((Over.pullback U.hom).obj Y)) :
    projection H i P ≫ a.hom.left ≫ Limits.pullback.fst Y.hom U.hom ≫ Y.hom =
      ((reindex H i).obj P).X.hom ≫ K.hom := by
  rw [Limits.pullback.condition]
  change projection H i P ≫ a.hom.left ≫ ((Over.pullback U.hom).obj Y).hom ≫ U.hom = _
  rw [Over.w_assoc, ← Category.assoc]
  change (Limits.pullback.fst P.X.hom i.left ≫ P.X.hom) ≫ U.hom = _
  rw [Limits.pullback.condition, Category.assoc, Over.w]
  rfl

variable {i j}

/-- The two transported maps still agree on the overlap. -/
def viewSection {A : Patch ((baseChange b).obj G) i j}
    (s : A.Section ((Over.pullback b).obj Z)) : ((view G b i j).obj A).Section Z where
  a := legEquiv G Z b U A.P s.a
  b := legEquiv G Z b D A.Q s.b
  comm := by
    rw [legEquiv_fst, legEquiv_fst]
    have h := congrArg (· ≫ Limits.pullback.fst Z.hom b) s.comm
    simp only [Category.assoc] at h
    exact h

lemma viewSection_bijective (A : Patch ((baseChange b).obj G) i j) :
    Function.Bijective (viewSection G Z b (A := A)) := by
  constructor
  · intro s t h
    exact Section.ext ((legEquiv G Z b U A.P).injective (congrArg Section.a h))
      ((legEquiv G Z b D A.Q).injective (congrArg Section.b h))
  · intro t
    obtain ⟨a, ha⟩ := (legEquiv G Z b U A.P).surjective t.a
    obtain ⟨d, hd⟩ := (legEquiv G Z b D A.Q).surjective t.b
    refine ⟨⟨a, d, ?_⟩, Section.ext ha hd⟩
    apply Limits.pullback.hom_ext
    · have h := t.comm
      rw [← ha, ← hd, legEquiv_fst, legEquiv_fst] at h
      simp only [Category.assoc]
      exact h
    · change _ ≫ ((Over.pullback b).obj Z).hom = _ ≫ ((Over.pullback b).obj Z).hom
      simp only [Category.assoc]
      rw [leg_w j A.Q d, leg_w i A.P a, ← Category.assoc, Over.w]

lemma viewSection_precomp {A B : Patch ((baseChange b).obj G) i j}
    (s : B.Section ((Over.pullback b).obj Z)) (v : A ⟶ B) :
    viewSection G Z b (s.precomp v) = (viewSection G Z b s).precomp ((view G b i j).map v) :=
  Section.ext
    (EquivariantMap.ext (Category.assoc v.f.iso.hom s.a.hom
      (QuotientObject.targetComparison Z b U.hom (U.hom ≫ b) rfl).hom))
    (EquivariantMap.ext (Category.assoc v.g.iso.hom s.b.hom
      (QuotientObject.targetComparison Z b D.hom (D.hom ≫ b) rfl).hom))

variable (i j)

/-- Regard a patch with sections under the pulled-back action as a patch over `S`. -/
def viewPairs : SectionPatch ((baseChange b).obj G) ((Over.pullback b).obj Z) i j ⥤
    SectionPatch G Z ((Over.map b).map i) ((Over.map b).map j) where
  obj B := ⟨(view G b i j).obj B.A, viewSection G Z b B.s⟩
  map {_ C} v := ⟨(view G b i j).map v.e,
    (viewSection_precomp G Z b C.s v.e).symm.trans (congrArg (viewSection G Z b) v.comm)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance viewPairs_isEquivalence : (viewPairs G Z b i j).IsEquivalence where
  faithful := by
    constructor
    intro B C v w h
    exact SectionPatch.Hom.ext ((view G b i j).map_injective (congrArg SectionPatch.Hom.e h))
  full := by
    constructor
    intro B C v
    obtain ⟨f, hf⟩ := (view G b i j).map_surjective (X := B.A) (Y := C.A) v.e
    refine ⟨⟨f, (viewSection_bijective G Z b B.A).injective ?_⟩, SectionPatch.Hom.ext hf⟩
    rw [viewSection_precomp, hf]
    exact v.comm
  essSurj := by
    constructor
    intro B
    obtain ⟨A, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (view G b i j) B.A
    obtain ⟨s, hs⟩ := (viewSection_bijective G Z b A).surjective (B.s.precomp e.hom)
    let C : SectionPatch ((baseChange b).obj G) ((Over.pullback b).obj Z) i j := ⟨A, s⟩
    let v : (viewPairs G Z b i j).obj C ⟶ B := ⟨e.hom, hs.symm⟩
    exact ⟨C, ⟨(Groupoid.isoEquivHom _ _).symm v⟩⟩

lemma legEquiv_pullback (U : Over T) {P : FppfTorsor G} (a : P.EquivariantMap Z) :
    (a.pullback ((Over.map b).obj U).hom).precomp ((comparison G b U).hom.app P) =
      legEquiv G Z b U ((P.pullback b).pullback U.hom) ((a.pullback b).pullback U.hom) := by
  apply EquivariantMap.ext
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · change (((comparison G b U).hom.app P).iso.hom.left ≫
        (a.pullback ((Over.map b).obj U).hom).hom.left) ≫
          Limits.pullback.fst Z.hom ((Over.map b).obj U).hom = _
    rw [Category.assoc, EquivariantMap.pullback_fst, legEquiv_fst,
      EquivariantMap.pullback_fst_assoc, EquivariantMap.pullback_fst]
    exact comparison_fst_assoc G b U P a.hom.left
  · exact (Over.w _).trans (Over.w _).symm

/-- The canonical isomorphisms on the two pieces preserve the equivariant maps. -/
def restrictPairsHom (B : QuotientObject G Z) :
    (viewPairs G Z b i j).obj ((QuotientObject.restrictPatch ((baseChange b).obj G)
      ((Over.pullback b).obj Z) i j).obj ((QuotientObject.pullbackFunctor G Z b).obj B)) ⟶
    (QuotientObject.restrictPatch G Z ((Over.map b).map i) ((Over.map b).map j)).obj B where
  e := restrictHom G b i j B.P
  comm := Section.ext (legEquiv_pullback G Z b U B.a) (legEquiv_pullback G Z b D B.a)

/-- Restriction of a global pair to a span over `T` agrees with direct restriction
along the composite span over `S`. -/
def restrictPairsIso :
    QuotientObject.pullbackFunctor G Z b ⋙ QuotientObject.restrictPatch ((baseChange b).obj G)
      ((Over.pullback b).obj Z) i j ⋙ viewPairs G Z b i j ≅
    QuotientObject.restrictPatch G Z ((Over.map b).map i) ((Over.map b).map j) :=
  NatIso.ofComponents (fun B => (Groupoid.isoEquivHom _ _).symm (restrictPairsHom G Z b i j B))
    (fun v => SectionPatch.Hom.ext ((restrictIso G b i j).hom.naturality v.e))

end Patch.BaseChange
end Langlands.GroupScheme.FppfTorsor
