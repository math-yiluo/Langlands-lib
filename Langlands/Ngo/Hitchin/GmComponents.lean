import Langlands.Ngo.Hitchin.GmFrames
import Langlands.Ngo.Hitchin.LineComponents
import Langlands.Ngo.Hitchin.PicardProduct
import Langlands.GroupScheme.IntegralModel.Multiplicative

/-! # Components of multiplicative torsors via the ordinary Picard group -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- The multiplicative group identifications for a projection and a section
agree with the comparison through pullback along the identity. -/
theorem gmSectionComparison {X T : Scheme.{u}} (p : T ⟶ X) (s : X ⟶ T) (h : s ≫ p = 𝟙 X) :
    (baseChange s).mapIso (Gm.baseChangeIso p) ≪≫ Gm.baseChangeIso s =
      Descent.pullbackComparison p s (𝟙 X) h (Gm X).toGrp ≪≫ baseChangeIdIso (Gm X).toGrp := by
  apply Iso.ext
  apply hom_ext_points
  intro U x
  apply (Gm.pointsEquiv X U).injective
  simp only [Iso.trans_hom, Functor.mapIso_hom, Grp.comp_hom_hom, ← Category.assoc]
  rw [Gm.pointsEquiv_baseChangeIso_hom, Gm.baseChangeUnitsEquiv_apply,
    baseChangePointsEquiv_comp, Gm.pointsEquiv_baseChangeIso_hom,
    Gm.baseChangeUnitsEquiv_apply]
  apply Units.ext
  simp only [Gm.pointsEquiv_val, baseChangePointsEquiv_left, Over.comp_left,
    baseChangeIdIso_hom_left, Category.assoc, Descent.pullbackComparison_hom_fst_assoc]
  rfl

variable {k : Type u} [Field k] (Y : Over (Spec (.of k))) {S : Over (Spec (.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "Pic" => Langlands.AlgebraicGeometry.Picard.Group

/-- Convert the acting group of a family into the intrinsic multiplicative group. -/
def gmFamily (S : Over (Spec (.of k))) :
    Fiber (Gm Y.left).toGrp (family Y S) ≌ GmTorsor (family Y S).left :=
  changeGroupEquivalence (Gm.baseChangeIso (family Y S).hom)

/-- The fibre in the torsor description is the usual restriction on the product. -/
def gmFamilyFiberIso (s : pt ⟶ S) (P : Fiber (Gm Y.left).toGrp (family Y S)) :
    (GmTorsor.pull (parameterFiber Y s).left).obj ((gmFamily Y S).functor.obj P) ≅
      (picardFiber Y (Gm Y.left) s).obj P := by
  let a := (parameterFiber Y s).left
  let b := (family Y S).hom
  let Q := P.pullback a
  let i := Gm.baseChangeIso b
  let j := Gm.baseChangeIso a
  let l := groupComparison (Gm Y.left).toGrp (parameterFiber Y s)
  let r := baseChangeIdIso (Gm Y.left).toGrp
  have e : (baseChange a).mapIso i ≪≫ j = l ≪≫ r :=
    gmSectionComparison b a (Over.w (parameterFiber Y s))
  exact (Groupoid.isoEquivHom _ _).symm ((P.changeGroupPullback i a).changeGroup j) ≪≫
    (Groupoid.isoEquivHom _ _).symm (Q.changeGroupTrans ((baseChange a).mapIso i) j) ≪≫
    eqToIso (congrArg (fun d => Q.changeGroup d) e) ≪≫ ((Groupoid.isoEquivHom _ _).symm (Q.changeGroupTrans l r)).symm

namespace GmFrameEquivalence

variable (E : GmFrameEquivalence.{u})

theorem toClass_fiber (s : pt ⟶ S) (P : Fiber (Gm Y.left).toGrp (family Y S)) :
    E.toClass ((picardFiber Y (Gm Y.left) s).obj P) =
      Group.pullback (parameterFiber Y s).left (E.toClass ((gmFamily Y S).functor.obj P)) :=
  ((E.toClass_eq_iff _ _).mpr ⟨(gmFamilyFiberIso Y s P).symm⟩).trans (E.toClass_pull _ _)

/-- The class of a multiplicative torsor modulo connected line bundle families. -/
def toLineComponents : picardComponents Y (Gm Y.left) → lineComponents Y :=
  Quot.lift (fun P => lineClass Y (E.toClass P)) (by
    intro P Q h
    cases h with
    | iso i => rw [(E.toClass_eq_iff _ _).mpr ⟨i⟩]
    | family s t A =>
      rw [E.toClass_fiber Y s A, E.toClass_fiber Y t A]
      exact lineClass_family Y s t _)

private def ofLine (a : Pic Y.left) : picardComponents Y (Gm Y.left) :=
  picardClass Y (Gm Y.left) ((E.toClass_surjective Y.left a).choose)

private theorem ofLine_toClass (P : GmTorsor Y.left) :
    E.ofLine Y (E.toClass P) = picardClass Y (Gm Y.left) P := by
  obtain ⟨i⟩ := (E.toClass_eq_iff _ _).mp ((E.toClass_surjective Y.left (E.toClass P)).choose_spec)
  exact picardClass_iso Y (Gm Y.left) i

private theorem ofLine_step {a b : Pic Y.left} (h : LineStep Y a b) :
    E.ofLine Y a = E.ofLine Y b := by
  cases h with
  | @family S _ s t L =>
    obtain ⟨P, rfl⟩ := E.toClass_surjective (family Y S).left L
    let A := (gmFamily Y S).inverse.obj P
    have e : E.toClass ((gmFamily Y S).functor.obj A) = E.toClass P :=
      (E.toClass_eq_iff _ _).mpr ⟨(gmFamily Y S).counitIso.app P⟩
    rw [← e, ← E.toClass_fiber Y s A, ← E.toClass_fiber Y t A,
      E.ofLine_toClass, E.ofLine_toClass]
    exact picardClass_family Y (Gm Y.left) s t A

/-- Frames send a component of line bundles to a component of torsors. -/
def ofLineComponents : lineComponents Y → picardComponents Y (Gm Y.left) :=
  Quotient.lift (s := (lineCongruence Y).toSetoid) (E.ofLine Y) (by
    intro a b h
    change Relation.EqvGen (LineStep Y) a b at h
    induction h with
    | rel _ _ p => exact E.ofLine_step Y p
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik)

attribute [local instance] isAffineHom_gm smooth_gm

/-- The component group of multiplicative torsors is the quotient of the
ordinary Picard group by connected families of line bundles. -/
def componentsEquiv : picardComponents Y (Gm Y.left) ≃+ lineComponents Y where
  toFun := E.toLineComponents Y
  invFun := E.ofLineComponents Y
  left_inv x := by
    obtain ⟨P, rfl⟩ := picardClass_surjective Y (Gm Y.left) x
    exact E.ofLine_toClass Y P
  right_inv x := by
    obtain ⟨a, rfl⟩ := lineClass_surjective Y x
    obtain ⟨P, rfl⟩ := E.toClass_surjective Y.left a
    change E.toLineComponents Y (E.ofLine Y (E.toClass P)) = _
    rw [E.ofLine_toClass]
    rfl
  map_add' x y := by
    obtain ⟨P, rfl⟩ := picardClass_surjective Y (Gm Y.left) x
    obtain ⟨Q, rfl⟩ := picardClass_surjective Y (Gm Y.left) y
    let D := picardProduct Y (Gm Y.left) P Q
    rw [← picardClass_product Y (Gm Y.left) D]
    exact (congrArg (lineClass Y) (E.product D)).trans (map_add (lineClass Y) _ _)

theorem componentsEquiv_class (P : GmTorsor Y.left) :
    E.componentsEquiv Y (picardClass Y (Gm Y.left) P) = lineClass Y (E.toClass P) := rfl

theorem componentsEquiv_frame (L : PicardGroupoid Y.left) :
    E.componentsEquiv Y (picardClass Y (Gm Y.left) ((E.equiv Y.left).functor.obj L)) =
      lineClass Y L.of.classOf :=
  congrArg (lineClass Y) (E.toClass_frame L)

end GmFrameEquivalence
end Langlands.Ngo.Hitchin
