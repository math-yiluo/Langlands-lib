import Langlands.Ngo.Hitchin.CentralizerAction

/-! # The quotient description of a fixed Hitchin fibre -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.SchemeAction.InvariantPullback
open Langlands.GroupScheme.FppfTorsor.TwistBaseChange
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.HiggsFiber
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V]
  (a : Parameter X C S) (χ : V ⟶ C) (h : HiggsPair.Invariant G χ)

/-- The scheme of field values with prescribed characteristic on the curve family. -/
def fieldSpace (_h : HiggsPair.Invariant G χ) : Over (family X S).left := cover χ a

instance [IsAffineHom χ.left] : IsAffineHom (fieldSpace a χ h).hom :=
  isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback χ.left a.left) ‹IsAffineHom χ.left›

include h in
private theorem invariantOnPoints : SchemeAction.IsInvariant (W := G) b χ :=
  fun _ g x => h.on_points χ g x

instance fieldAction : ModObj (familyGroup X G S).X (fieldSpace a χ h) :=
  SchemeAction.invariantPullback (W := G) b χ a (invariantOnPoints χ h)

/-- Inclusion of the fibre in the full bundle of field values. -/
def fieldInclusion : fieldSpace a χ h ⟶ (Over.pullback (family X S).hom).obj V :=
  (point (family X S).hom V _).symm (proj χ a)

variable {a χ h} {R : Over (family X S).left}

private theorem project_fieldInclusion (z : R ⟶ fieldSpace a χ h) :
    point (family X S).hom V R (z ≫ fieldInclusion a χ h) = project χ a z := by
  rw [(Over.mapPullbackAdj (family X S).hom).homEquiv_naturality_left_symm z]
  exact congrArg ((Over.map (family X S).hom).map z ≫ ·)
    ((point (family X S).hom V (fieldSpace a χ h)).apply_symm_apply (proj χ a))

instance : Mono (fieldInclusion a χ h) where
  right_cancellation {R} f g e := by
    apply project_injective χ a
    rw [← project_fieldInclusion f, ← project_fieldInclusion g, e]

theorem fieldInclusion_smul (g : R ⟶ (familyGroup X G S).X) (z : R ⟶ fieldSpace a χ h) :
    (g • z) ≫ fieldInclusion a χ h = g • (z ≫ fieldInclusion a χ h) := by
  apply (point (family X S).hom V R).injective
  rw [project_fieldInclusion, point_smul (family X S).hom G V, project_fieldInclusion]
  exact SchemeAction.invariantPullback_act (W := G) b χ a (invariantOnPoints χ h) g z

/-- The characteristic condition factors the field through the scheme fibre. -/
def liftField (P : HiggsFiber X a χ h) : P.pair.bundle.X ⟶ fieldSpace a χ h :=
  Over.homMk (pullback.lift (P.pair.fieldMap.hom.left ≫ pullback.fst V.hom (family X S).hom)
    P.pair.bundle.X.hom (by
      rw [Category.assoc, ← characteristicParameter_fac X χ h P.pair, P.parameter]))
    (pullback.lift_snd _ _ _)

@[reassoc (attr := simp)] theorem liftField_fac (P : HiggsFiber X a χ h) :
    P.liftField ≫ fieldInclusion a χ h = P.pair.fieldMap.hom := by
  apply (point (family X S).hom V _).injective
  rw [project_fieldInclusion]
  apply Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _

/-- Regard a pair in the fibre as a torsor mapping to the scheme fibre. -/
def fixedField (P : HiggsFiber X a χ h) : QuotientObject (familyGroup X G S) (fieldSpace a χ h) where
  P := P.pair.bundle
  a := ⟨P.liftField, by
    intro R g r
    rw [← cancel_mono (fieldInclusion a χ h), Category.assoc, liftField_fac,
      P.pair.fieldMap.equivariant, fieldInclusion_smul, Category.assoc, liftField_fac]⟩

variable (a χ h)

/-- The functor to the quotient by the group on the curve family. -/
def toFixedField : HiggsFiber X a χ h ⥤ QuotientObject (familyGroup X G S) (fieldSpace a χ h) where
  obj := fixedField
  map {P Q} f := ⟨f.hom.bundleMap, by
    change f.hom.bundleMap.iso.hom ≫ Q.liftField = P.liftField
    rw [← cancel_mono (fieldInclusion a χ h), Category.assoc, liftField_fac, liftField_fac]
    exact f.hom.comm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {a χ h}

/-- Recover the Higgs pair by composing with the inclusion. -/
def fromField (P : QuotientObject (familyGroup X G S) (fieldSpace a χ h)) :
    HiggsFiber X a χ h := by
  let W : Higgs X G V S := ⟨P.P, ⟨P.a.hom ≫ fieldInclusion a χ h, by
    intro R g r
    rw [← Category.assoc, P.a.equivariant, fieldInclusion_smul, Category.assoc]⟩⟩
  refine ⟨W, ?_⟩
  apply Over.OverMorphism.ext
  rw [← cancel_epi W.bundle.X.hom, characteristicParameter_fac]
  have e := congrArg Over.Hom.left (project_fieldInclusion P.a.hom)
  change (P.a.hom ≫ fieldInclusion a χ h).left ≫ pullback.fst V.hom (family X S).hom =
    P.a.hom.left ≫ pullback.fst χ.left a.left at e
  rw [← Category.assoc, show W.fieldMap.hom = P.a.hom ≫ fieldInclusion a χ h from rfl, e,
    Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ a.left) (Over.w P.a.hom)

variable (a χ h)

def fromFixedField : QuotientObject (familyGroup X G S) (fieldSpace a χ h) ⥤ HiggsFiber X a χ h where
  obj := fromField
  map {P Q} f := InducedCategory.homMk ⟨f.e, by
    change f.e.iso.hom ≫ Q.a.hom ≫ fieldInclusion a χ h = P.a.hom ≫ fieldInclusion a χ h
    rw [← Category.assoc, f.comm]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A fixed characteristic fibre is a quotient groupoid for the pullback of the
characteristic morphism. The two functors preserve the actual underlying torsors. -/
def fixedFieldEquivalence : HiggsFiber X a χ h ≌
    QuotientObject (familyGroup X G S) (fieldSpace a χ h) := by
  refine CategoryTheory.Equivalence.mk (toFixedField a χ h) (fromFixedField a χ h) ?_ ?_
  · refine NatIso.ofComponents (fun P => asIso (InducedCategory.homMk
      ⟨𝟙 P.pair.bundle, ?_⟩)) ?_
    · change 𝟙 _ ≫ P.liftField ≫ fieldInclusion a χ h = P.pair.fieldMap.hom
      rw [Category.id_comp, liftField_fac]
    · intro P Q f
      apply InducedCategory.hom_ext
      apply HiggsPair.Hom.ext
      exact (Category.comp_id f.hom.bundleMap).trans (Category.id_comp _).symm
  · refine NatIso.ofComponents (fun P => asIso (show (fromField P).fixedField ⟶ P from
      ⟨𝟙 P.P, ?_⟩)) ?_
    · change 𝟙 _ ≫ P.a.hom = (fromField P).liftField
      rw [Category.id_comp, ← cancel_mono (fieldInclusion a χ h), liftField_fac]
      rfl
    · intro P Q f
      apply QuotientObject.Hom.ext
      exact (Category.comp_id f.e).trans (Category.id_comp _).symm

end Langlands.Ngo.Hitchin.HiggsFiber
