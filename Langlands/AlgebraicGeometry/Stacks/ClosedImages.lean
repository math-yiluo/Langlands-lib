import Langlands.AlgebraicGeometry.Stacks.DiagonalLocus

/-! # Closed images for maps to separated stacks and descent of universal closedness -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck
open Langlands.CategoryTheory

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Stacks.PointGeometry

variable {S : Scheme.{u}} {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
  {U V T : Over S}

variable (α : Pseudofunctor.StrongTrans F G)

/-- Pull back a comparison of two objects, transporting the source object along `α`. -/
def liftComparison {ξ : Obj F U} {η : Obj G T} (a : V ⟶ U) (b : V ⟶ T)
    (e : pull a (act α ξ) ≅ pull b η) {R : Over S} (i : R ⟶ V) (j : R ⟶ T) (h : i ≫ b = j) :
    act α (pull (i ≫ a) ξ) ≅ pull j η :=
  natIso α _ ξ ≪≫ PseudofunctorPointFiber.pullIso e i (i ≫ a) j rfl h

/-- Incidence with `η` over `T`, with the source point constrained to `Z`. -/
def incidence (η : Obj G T) (Z : Set (Points F)) : Set (Points (baseChange F T.hom)) :=
  {p | ∃ (R : Over T.left) (ξ : Obj F ((Over.map T.hom).obj R)) (r : R.left),
    pt (F := baseChange F T.hom) (U := R) ξ r = p ∧ pt ξ r ∈ Z ∧
    Nonempty (act α ξ ≅ pull (down T R) η)}

private lemma incidence_image [∀ A, IsGroupoid (Obj G A)] (η : Obj G T) (Z : Set (Points F)) :
    pt η ⁻¹' (pointsMap α '' Z) = pointsToBase (baseChange F T.hom) '' incidence α η Z := by
  ext t
  constructor
  · rintro ⟨p, hp, h⟩
    induction p using points_induction with
    | h X x =>
      change pt (act α X.fiber) x = pt η t at h
      obtain ⟨V, a, b, v, ha, hb, ⟨e⟩⟩ := refine_eq h
      let R := Over.mk b.left
      let ξ := pull (adjust b ≫ a) X.fiber
      refine ⟨_, ⟨R, ξ, v, rfl, ?_, ⟨liftComparison α a b e _ _ (adjust_comp b)⟩⟩, hb⟩
      have eq : pt ξ v = pt X.fiber x := (pointOf_pullback _ _ _).trans (congrArg (pt X.fiber) ha)
      exact eq.symm ▸ hp
  · rintro ⟨_, ⟨R, ξ, r, rfl, hz, ⟨e⟩⟩, rfl⟩
    exact ⟨_, hz, (pointOf_iso e r).trans (pointOf_pullback (down T R) η r)⟩

private def compareOver (η : Obj G T) {R R' : Over T.left} (a : R' ⟶ R) :
    pull ((Over.map T.hom).map a) (pull (down T R) η) ≅ pull (down T R') η := by
  refine (cmp _ _ η).symm ≪≫ eqToIso ?_
  have h : (Over.map T.hom).map a ≫ down T R = down T R' := Over.OverMorphism.ext (Over.w a)
  rw [h]

private lemma incidence_test [∀ A, IsGroupoid (Obj (baseChange F T.hom) A)]
    (η : Obj G T) (Z : Set (Points F)) (R : Over T.left) (ξ : Obj F ((Over.map T.hom).obj R)) :
    pt (F := baseChange F T.hom) (U := R) ξ ⁻¹' incidence α η Z =
      (pt ξ ⁻¹' Z) ∩ locus (act α ξ) (pull (down T R) η) := by
  ext r
  constructor
  · rintro ⟨R', ξ', r', h, hz, ⟨e⟩⟩
    obtain ⟨W, a, b, w, ha, hb, ⟨i⟩⟩ := refine_eq (F := baseChange F T.hom) h
    let A := (Over.map T.hom).map a
    let B := (Over.map T.hom).map b
    change pull A ξ' ≅ pull B ξ at i
    constructor
    · change pt ξ r ∈ Z
      have eq : pt ξ' (a.left w) = pt ξ (b.left w) := pt_eq A B i w
      rw [ha, hb] at eq
      exact eq ▸ hz
    · refine ⟨_, B, w, hb, ⟨?_⟩⟩
      exact (natIso α B ξ).symm ≪≫ (α.app _).toFunctor.mapIso i.symm ≪≫ natIso α A ξ' ≪≫
        (G.map A.op.toLoc).toFunctor.mapIso e ≪≫ compareOver η a ≪≫ (compareOver η b).symm
  · rintro ⟨hz, W, b, w, hb, ⟨i⟩⟩
    let W' := Over.mk (b.left ≫ R.hom)
    let c : W' ⟶ R := Over.homMk b.left
    let C := (Over.map T.hom).map c
    let l : (Over.map T.hom).obj W' ⟶ W := Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ W.hom = (b.left ≫ R.hom) ≫ T.hom
      rw [Category.id_comp, Category.assoc]
      exact (Over.w b).symm)
    have hl : l ≫ b = C := Over.OverMorphism.ext (Category.id_comp _)
    refine ⟨W', pull C ξ, w, ?_, ?_, ⟨natIso α C ξ ≪≫
      PseudofunctorPointFiber.pullIso i l C C hl hl ≪≫ compareOver η c⟩⟩
    · exact (pointOf_pullback (F := baseChange F T.hom) c ξ w).trans
        (congrArg (pt (F := baseChange F T.hom) (U := R) ξ) hb)
    · have eq : pt (pull C ξ) w = pt ξ r := (pointOf_pullback C ξ w).trans (congrArg (pt ξ) hb)
      exact eq.symm ▸ (show pt ξ r ∈ Z from hz)

lemma closedMap (hf : IsProperStack F) (hg : IsGroupoidStack G) (hs : IsSeparatedStack G) :
    IsClosedMap (pointsMap α) := by
  let := hg.groupoids
  intro Z hZ
  apply isClosed_points_iff.mpr
  rintro ⟨T, η⟩
  rw [show pointOf (F := G) ⟨T, η⟩ = pt η from rfl, incidence_image]
  apply hf.universallyClosed
  apply isClosed_points_iff.mpr
  rintro ⟨R, ξ⟩
  let := (hf.toIsGroupoidStack.baseChange T.hom).groupoids
  rw [incidence_test α η Z R ξ]
  exact (hZ.preimage (continuous_pointOf _)).inter (locus_closed hs _ _)

variable {B : Scheme.{u}} (s : B ⟶ S)

/-- Apply the transformation to every representative over the new base. -/
def baseMap : Points (baseChange F s) → Points (baseChange G s) :=
  Quot.lift (fun p : MarkedPoint (baseChange F s) =>
    pt (F := baseChange G s) (U := p.1.base)
      (act α (U := (Over.map s).obj p.1.base) p.1.fiber) p.2) (by
        rintro _ _ ⟨f, x⟩
        rename_i X Y
        refine pointOf_map (F := baseChange G s)
          (X := ⟨X.base, act α (U := (Over.map s).obj X.base) X.fiber⟩)
          (Y := ⟨Y.base, act α (U := (Over.map s).obj Y.base) Y.fiber⟩) ⟨f.base, ?_⟩ x
        exact (α.app (.mk (op ((Over.map s).obj X.base)))).toFunctor.map f.fiber ≫
          (natIso α ((Over.map s).map f.base) Y.fiber).hom)

lemma baseMap_surjective (hg : IsGroupoidStack G) (h : Function.Surjective (pointsMap α)) :
    Function.Surjective (baseMap α s) := by
  let := hg.groupoids
  intro p
  induction p using points_induction with
  | h Y y =>
    let T := (Over.map s).obj Y.base
    let η : Obj G T := Y.fiber
    obtain ⟨q, hq⟩ := h (pt η y)
    induction q using points_induction with
    | h X x =>
      change pt (act α X.fiber) x = pt η y at hq
      obtain ⟨V, a, b, v, _, hb, ⟨e⟩⟩ := refine_eq hq
      let W := Over.mk (b.left ≫ Y.base.hom)
      let c : W ⟶ Y.base := Over.homMk b.left
      let i : (Over.map s).obj W ⟶ V := Over.homMk (𝟙 _) (by
        change 𝟙 _ ≫ V.hom = (b.left ≫ Y.base.hom) ≫ s
        rw [Category.id_comp, Category.assoc]
        exact (Over.w b).symm)
      have hi : i ≫ b = (Over.map s).map c := Over.OverMorphism.ext (Category.id_comp _)
      let ξ := pull (i ≫ a) X.fiber
      let j : act α ξ ≅ pull (F := baseChange G s) c Y.fiber := liftComparison α a b e i _ hi
      refine ⟨pt (F := baseChange F s) (U := W) ξ v, ?_⟩
      exact (pointOf_iso (F := baseChange G s) (T := W) j v).trans
        ((pointOf_pullback (F := baseChange G s) c Y.fiber v).trans (congrArg (pointOf Y) hb))

lemma universallyClosed (hf : UniversallyClosedStack F) (hg : IsGroupoidStack G)
    (h : Function.Surjective (pointsMap α)) : UniversallyClosedStack G := by
  intro B s Z hZ
  have eq : pointsToBase (baseChange G s) ∘ baseMap α s = pointsToBase (baseChange F s) := by
    funext p
    induction p using points_induction
    rfl
  have hc : Continuous (baseMap α s) := by
    apply continuous_points_iff.mpr
    intro X
    exact continuous_pointOf (F := baseChange G s)
      ⟨X.base, act α (U := (Over.map s).obj X.base) X.fiber⟩
  have h' := hf B s _ (hZ.preimage hc)
  rwa [← eq, Set.image_comp, Set.image_preimage_eq _ (baseMap_surjective α s hg h)] at h'

end Langlands.AlgebraicGeometry.Stacks.PointGeometry
