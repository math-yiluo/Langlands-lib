import Langlands.Ngo.Hitchin.UnitTorsorBaseChange
import Langlands.Ngo.Hitchin.GmComponents

/-! # Components of the Picard groupoid of a group of units -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.AlgebraicSpace.WeilRestrictionBaseChange
open Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Section
variable {Y Z Y' Z' : Scheme.{u}} {p : Z ⟶ Y} {p' : Z' ⟶ Y'} {q : Z' ⟶ Z} {b : Y' ⟶ Y}
  {s : Y ⟶ Y'} {t : Z ⟶ Z'} {J : CommGroupScheme Y} (E : UnitRestriction p J)
  (h : IsPullback q p' p b) (d : IsPullback t p p' s) (hs : s ≫ b = 𝟙 Y) (ht : t ≫ q = 𝟙 Z)

private def retractTest (T : Over Y) : T ⟶ (Over.map b).obj ((Over.map s).obj T) :=
  Over.homMk (𝟙 _) (by simp [hs])

include ht in
private lemma retractTest_left (T : Over Y) :
    ((Over.pullback p).map (retractTest hs T)).left =
      (testIso d T).hom.left ≫ (testIso h ((Over.map s).obj T)).hom.left := by
  apply pullback.hom_ext
  · symm
    refine (Category.assoc _ _ _).trans ((congrArg ((testIso d T).hom.left ≫ ·)
      (testIso_hom_fst h ((Over.map s).obj T))).trans ((testIso_hom_fst d T).trans ?_))
    simp [retractTest]
  · symm
    refine (Category.assoc _ _ _).trans ((congrArg ((testIso d T).hom.left ≫ ·)
      (testIso_hom_snd h ((Over.map s).obj T))).trans ((testIso_hom_snd_assoc d T q).trans ?_))
    rw [ht, Category.comp_id]
    exact (Over.w ((Over.pullback p).map (retractTest hs T))).symm

include ht in
/-- After base change along a projection and a compatible section, identifying
both pullbacks of the group with the original group preserves the unit map. -/
theorem UnitRestriction.points_section (T : Over Y)
    (g : T ⟶ ((GroupScheme.baseChange s).obj ((GroupScheme.baseChange b).obj J.toGrp)).X) :
    E.points T (g ≫ (Descent.pullbackComparison b s (𝟙 Y) hs J.toGrp ≪≫
      baseChangeIdIso J.toGrp).hom.hom.hom) = ((E.baseChange h).baseChange d).points T g := by
  let x := baseChangePointsEquiv b J.toGrp ((Over.map s).obj T)
    (baseChangePointsEquiv s ((GroupScheme.baseChange b).obj J.toGrp) T g)
  have e : g ≫ (Descent.pullbackComparison b s (𝟙 Y) hs J.toGrp ≪≫
      baseChangeIdIso J.toGrp).hom.hom.hom = retractTest hs T ≫ x := by
    apply Over.OverMorphism.ext
    simp only [Iso.trans_hom, Grp.comp_hom_hom, Over.comp_left, baseChangeIdIso_hom_left,
      Category.assoc, Descent.pullbackComparison_hom_fst, x, baseChangePointsEquiv_left,
      retractTest, Over.homMk_left, Category.id_comp]
  rw [e, E.natural]
  apply Units.ext
  change ((Over.pullback p).map (retractTest hs T)).left.appTop (E.points _ x).val = _
  rw [retractTest_left h d hs ht T, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rfl

end Section

section Family
variable {B : Scheme.{u}} {Y Z : Over B} (p : Z ⟶ Y) (S : Over B)

/-- The cover after taking the product with the parameter scheme. -/
def unitFamilyMap : (family Z S).left ⟶ (family Y S).left :=
  pullback.lift (projection Z S) ((family Z S).hom ≫ p.left) (by
    rw [Category.assoc, Over.w]; exact pullback.condition)

theorem unitFamilySquare :
    IsPullback (family Z S).hom (unitFamilyMap p S) p.left (family Y S).hom := by
  refine IsPullback.of_bot ?_ (pullback.lift_snd _ _ _).symm
    (IsPullback.of_hasPullback S.hom Y.hom).flip
  rw [unitFamilyMap, pullback.lift_fst, Over.w]
  exact (IsPullback.of_hasPullback S.hom Z.hom).flip

end Family

variable {k : Type u} [Field k] {Y Z : Over (Spec (.of k))} (p : Z ⟶ Y)
  {S : Over (Spec (.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

theorem unitFiberSquare (s : pt ⟶ S) :
    IsPullback (parameterFiber Z s).left p.left (unitFamilyMap p S) (parameterFiber Y s).left := by
  refine IsPullback.of_right ?_ ?_ (unitFamilySquare p S)
  · rw [Over.w, Over.w]
    exact IsPullback.id_horiz _
  · apply pullback.hom_ext
    · simp [unitFamilyMap, projection, parameterFiber]
    · simp [unitFamilyMap, parameterFiber]

namespace UnitTorsorEquivalence

variable {J : CommGroupScheme Y.left} {E : UnitRestriction p.left J}
  (F : UnitTorsorEquivalence E) (L : GmFrameEquivalence.{u})

/-- Taking a fibre of a family of torsors restricts its line class to the
corresponding fibre of the covering scheme. -/
theorem toClass_fiber (G : UnitTorsorEquivalence (E.baseChange (unitFamilySquare p S)))
    (s : pt ⟶ S) (P : Fiber J.toGrp (family Y S)) :
    F.toClass L ((picardFiber Y J s).obj P) =
      Group.pullback (parameterFiber Z s).left (G.toClass L P) := by
  let l := groupComparison J.toGrp (parameterFiber Y s)
  let r := baseChangeIdIso J.toGrp
  let Q := P.pullback (parameterFiber Y s).left
  have e : (picardFiber Y J s).obj P ≅ Q.changeGroup (l ≪≫ r) :=
    (Groupoid.isoEquivHom _ _).symm (Q.changeGroupTrans l r)
  refine ((F.toClass_eq_iff L _ _).mpr ⟨e⟩).trans ?_
  exact G.toClass_pull F (unitFiberSquare p s) (l ≪≫ r)
    (E.points_section (unitFamilySquare p S) (unitFiberSquare p s)
      (Over.w (parameterFiber Y s)) (Over.w (parameterFiber Z s))) L P

variable (G : ∀ S : Over (Spec (.of k)), UnitTorsorEquivalence (E.baseChange (unitFamilySquare p S)))
local notation "Pic" => Langlands.AlgebraicGeometry.Picard.Group

/-- The line component underlying a component of torsors. -/
def toLineComponents : picardComponents Y J → lineComponents Z :=
  Quot.lift (fun P => lineClass Z (F.toClass L P)) (by
    intro P Q h
    cases h with
    | iso i => rw [(F.toClass_eq_iff L _ _).mpr ⟨i⟩]
    | @family S _ s t A =>
      rw [F.toClass_fiber p L (G S) s A, F.toClass_fiber p L (G S) t A]
      exact lineClass_family Z s t _)

private def ofLine (a : Pic Z.left) : picardComponents Y J :=
  picardClass Y J ((F.toClass_surjective L a).choose)

private theorem ofLine_toClass (P : FppfTorsor J.toGrp) :
    F.ofLine p L (F.toClass L P) = picardClass Y J P := by
  obtain ⟨i⟩ := (F.toClass_eq_iff L _ _).mp ((F.toClass_surjective L (F.toClass L P)).choose_spec)
  exact picardClass_iso Y J i

include G in
private theorem ofLine_step {a b : Pic Z.left} (h : LineStep Z a b) :
    F.ofLine p L a = F.ofLine p L b := by
  cases h with
  | @family S _ s t M =>
    obtain ⟨P, rfl⟩ := (G S).toClass_surjective L M
    rw [← F.toClass_fiber p L (G S) s P, ← F.toClass_fiber p L (G S) t P,
      F.ofLine_toClass, F.ofLine_toClass]
    exact picardClass_family Y J s t P

/-- The component of restricted frames attached to a line component. -/
def ofLineComponents : lineComponents Z → picardComponents Y J :=
  Quotient.lift (s := (lineCongruence Z).toSetoid) (F.ofLine p L) (by
    intro a b h
    change Relation.EqvGen (LineStep Z) a b at h
    induction h with
    | rel _ _ r => exact F.ofLine_step p L G r
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik)

variable [IsAffineHom J.X.hom]

/-- The additive structure on components of torsors for the group of units gives
the ordinary Picard group of the cover modulo connected families. -/
def componentsEquiv : picardComponents Y J ≃+ lineComponents Z where
  toFun := F.toLineComponents p L G
  invFun := F.ofLineComponents p L G
  left_inv x := by
    obtain ⟨P, rfl⟩ := picardClass_surjective Y J x
    exact F.ofLine_toClass p L P
  right_inv x := by
    obtain ⟨a, rfl⟩ := lineClass_surjective Z x
    obtain ⟨P, rfl⟩ := F.toClass_surjective L a
    change F.toLineComponents p L G (F.ofLine p L (F.toClass L P)) = _
    rw [F.ofLine_toClass]
    rfl
  map_add' x y := by
    obtain ⟨P, rfl⟩ := picardClass_surjective Y J x
    obtain ⟨Q, rfl⟩ := picardClass_surjective Y J y
    let D := picardProduct Y J P Q
    rw [← picardClass_product Y J D]
    exact (congrArg (lineClass Z) (F.toClass_product L D)).trans (map_add (lineClass Z) _ _)

theorem componentsEquiv_class (P : FppfTorsor J.toGrp) :
    F.componentsEquiv p L G (picardClass Y J P) = lineClass Z (F.toClass L P) := rfl

theorem componentsEquiv_lines (M : PicardGroupoid Z.left) :
    F.componentsEquiv p L G (picardClass Y J ((F.lines L).functor.obj M)) =
      lineClass Z M.of.classOf :=
  congrArg (lineClass Z) (F.toClass_lines L M)

/-- The family equivalences are used only to pass to connected components. -/
theorem componentsEquiv_independent
    (G' : ∀ S : Over (Spec (.of k)), UnitTorsorEquivalence (E.baseChange (unitFamilySquare p S))) :
    F.componentsEquiv p L G = F.componentsEquiv p L G' := by
  ext x
  obtain ⟨P, rfl⟩ := picardClass_surjective Y J x
  rfl

end UnitTorsorEquivalence

variable {J : CommGroupScheme Y.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
  [IsFinite p.left] [Flat p.left] [LocallyOfFinitePresentation p.left]
  (E : UnitRestriction p.left J) (t : UnitTorsorStatement.{u})

/-- The hypotheses of the torsor comparison persist after taking products. -/
def UnitRestriction.familyEquivalence (S : Over (Spec (.of k))) :
    UnitTorsorEquivalence (E.baseChange (unitFamilySquare p S)) := by
  have : IsFinite (unitFamilyMap p S) :=
    MorphismProperty.of_isPullback (unitFamilySquare p S) inferInstance
  have : Flat (unitFamilyMap p S) :=
    MorphismProperty.of_isPullback (unitFamilySquare p S) inferInstance
  have : LocallyOfFinitePresentation (unitFamilyMap p S) :=
    MorphismProperty.of_isPullback (unitFamilySquare p S) inferInstance
  let H := (CommGroupScheme.baseChange (family Y S).hom).obj J
  have : IsAffineHom H.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom J.X.hom›
  have : Smooth H.X.hom :=
    MorphismProperty.pullback_snd (P := @Smooth) _ _ ‹Smooth J.X.hom›
  exact (t (unitFamilyMap p S) H (E.baseChange (unitFamilySquare p S))).some

/-- The equivalence for a finite locally free cover using the existence
of restriction of torsors also on products with parameter schemes. -/
def UnitRestriction.components (L : GmFrameEquivalence.{u}) :
    picardComponents Y J ≃+ lineComponents Z :=
  (t p.left J E).some.componentsEquiv p L (E.familyEquivalence p t)

theorem UnitRestriction.components_lines (L : GmFrameEquivalence.{u}) (M : PicardGroupoid Z.left) :
    E.components p t L (picardClass Y J (((t p.left J E).some.lines L).functor.obj M)) =
      lineClass Z M.of.classOf :=
  (t p.left J E).some.componentsEquiv_lines p L (E.familyEquivalence p t) M

end Langlands.Ngo.Hitchin
