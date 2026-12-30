import Langlands.Ngo.Hitchin.RegularFrameAction

/-! # Frames in a regular field fibre of a Picard twist -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.HiggsFiber
open scoped HiggsPair
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  {E : StabilizerEvaluation (G := G) b χ J.toGrp} {P Q : HiggsFiber X a χ h}
  {W : Over (family X S).left} {U : V.left.Opens}

/-- At a test over the curve, keep the points of the bundle giving the
specified field. A map acts on these points by its bundle map. -/
def fieldFrames (l : W ⟶ fieldSpace a χ h) : HiggsFiber X a χ h ⥤ Type u where
  obj P := {p : W ⟶ P.pair.bundle.X // p ≫ P.liftField = l}
  map {P Q} f := ↾fun p => ⟨p.val ≫ onBundle f, by
    rw [Category.assoc, show onBundle f ≫ Q.liftField = P.liftField from
      ((toFixedField a χ h).map f).comm, p.property]⟩
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact Category.comp_id p.val
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact (Category.assoc p.val (onBundle f) (onBundle g)).symm

variable [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]
    (he : E.IsRegularOn U) (R : Picard X J a) (p : W ⟶ P.pair.bundle.X)
    (hp : Set.range (P.fieldAt p).left ⊆ U)

include he hp in
/-- A regular frame detects the translating torsor point. -/
theorem rep_injective_left : Function.Injective (fun r => P.rep E R r p) := by
  let _ := P.action E
  intro r s h
  obtain ⟨j,⟨hj,hp'⟩,_⟩ := ((P.twistBundle E R).isTwist.fiber_iff r s p p).mp h
  have e : j = 1 := (P.existsUnique_translate he p p hp rfl).unique hp'
    (one_smul (W ⟶ (centralizer X J a).X) p)
  rw [e, one_smul] at hj
  exact hj

include he hp in
private theorem rep_exists_local (r : W ⟶ R.X) (y : W ⟶ (P.twist E R).pair.bundle.X)
    (hy : y ≫ (P.twist E R).liftField = p ≫ P.liftField) : ∃ s, P.rep E R s p = y := by
  let _ := P.action E
  let D := P.twistBundle E R
  obtain ⟨q,hq⟩ := (D.isTwist.pointEquiv r).surjective y
  change P.rep E R r q = y at hq
  rw [← hq, rep_liftField] at hy
  obtain ⟨j,hj,_⟩ := P.existsUnique_translate he p q hp hy.symm
  refine ⟨j⁻¹ • r, ?_⟩
  have e := D.invariant j (j⁻¹ • r) p
  change j • p = q at hj
  rw [smul_inv_smul, hj] at e
  exact e.symm.trans hq

include he hp in
/-- Descent of the unique section works even if the translating torsor
is not known in advance to have a section on the test. -/
theorem rep_exists_left (y : W ⟶ (P.twist E R).pair.bundle.X)
    (hy : y ≫ (P.twist E R).liftField = p ≫ P.liftField) : ∃ s, P.rep E R s p = y := by
  let π := snd R.X W
  have : EffectiveEpi π.left := by
    change EffectiveEpi (Limits.pullback.snd R.X.hom W.hom)
    infer_instance
  have hp' {T : Over (family X S).left} (t : T ⟶ W) : Set.range (P.fieldAt (t ≫ p)).left ⊆ U := by
    rw [← P.fieldAt_natural]
    rintro _ ⟨x,rfl⟩
    exact hp ⟨t.left x,rfl⟩
  obtain ⟨s,hs⟩ := rep_exists_local he R (π ≫ p) (hp' π) (fst R.X W) (π ≫ y) (by
    rw [Category.assoc, Category.assoc, hy])
  obtain ⟨r,hr⟩ := CocycleTorsor.exists_desc π s (by
    intro T t t' e
    apply rep_injective_left he R ((t ≫ π) ≫ p) (hp' _)
    dsimp only
    rw [Category.assoc, ← rep_natural, hs, ← Category.assoc t π p,
      ← Category.assoc t π y, e, Category.assoc, Category.assoc, ← rep_natural, hs])
  refine ⟨r,CocycleTorsor.hom_ext_of_effectiveEpi π ?_⟩
  rw [rep_natural, hr, hs]

/-- Product coordinates for a frame with fixed field. -/
def twistFrameChart (he : E.IsRegularOn U) (R : Picard X J a) (p : W ⟶ P.pair.bundle.X)
    (hp : Set.range (P.fieldAt p).left ⊆ U) {l : W ⟶ fieldSpace a χ h} (hl : p ≫ P.liftField = l) :
    (W ⟶ R.X) ≃ (fieldFrames l).obj (P.twist E R) :=
  Equiv.ofBijective (fun r => ⟨P.rep E R r p, (P.rep_liftField E R r p).trans hl⟩) (by
    constructor
    · intro r s e
      exact rep_injective_left he R p hp (congrArg Subtype.val e)
    · intro y
      obtain ⟨s,hs⟩ := rep_exists_left he R p hp y.val (y.property.trans hl.symm)
      exact ⟨s,Subtype.ext hs⟩)

end Langlands.Ngo.Hitchin.HiggsFiber
