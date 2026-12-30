import Langlands.Endoscopy.Weighted.MarkedTwistFrames
import Langlands.Endoscopy.Weighted.MarkedLoopTorsors

/-! # Evaluating a shift of the target Picard factor on frames -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.Ngo.Hitchin Langlands.Ngo.Hitchin.DiscProduct
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Endoscopy.Weighted.LoopPresentation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 9000

section Torsor
variable {S : Scheme.{u}} {H : GroupScheme S} [IsCommMonObj H.X]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    {W : Over S} (L : FppfTorsor H)

omit [IsAffineHom H.X.hom] in
/-- The section used in the inverse counit is represented by the same
point in the torsor and the opposite torsor. -/
theorem diagonal_section (D : ContractedProduct L.inverse L) (F : ContractedProduct L L.inverse)
    (l : W ⟶ L.X) :
    toUnit W ≫ ((1 : 𝟙_ (Over S) ⟶ H.X) ≫ (L.evaluation D).iso.inv) ≫
      (D.braiding F).iso.hom = lift l l ≫ F.q := by
  have h : toUnit W ≫ (1 : 𝟙_ (Over S) ⟶ H.X) ≫ (L.evaluation D).iso.inv = lift l l ≫ D.q := by
    apply (cancel_mono (L.evaluation D).iso.hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      MonObj.comp_one, Category.assoc, L.lift_evaluation]
    exact (L.difference_eq (one_smul _ l)).symm
  rw [← Category.assoc, h, Category.assoc, D.lift_braiding]

private theorem tensor_counit (R : FppfTorsor H) (l : W ⟶ L.X) (r : W ⟶ R.X) :
    r ≫ ((tensorEquivalence L).counitInv.app R).iso.hom =
      lift l (lift l r ≫ (tensorTorsors L.inverse R).q) ≫
        (tensorTorsors L (tensorTorsors L.inverse R).Q).q := by
  let D := tensorTorsors L.inverse L
  let F := tensorTorsors L L.inverse
  let s := ((1 : 𝟙_ (Over S) ⟶ H.X) ≫ (L.evaluation D).iso.inv) ≫ (D.braiding F).iso.hom
  let A := tensorTorsors F.Q R
  let B := tensorTorsors L.inverse R
  let C := tensorTorsors L B.Q
  change r ≫ (A.unitHom s).iso.hom ≫ (F.associator A B C).iso.hom = _
  rw [← Category.assoc, A.comp_unitHom, show toUnit W ≫ s = lift l l ≫ F.q from
    diagonal_section L D F l, Category.assoc, F.lift_associator]

/-- The transpose sends the product of the target frame and the loop frame
to the source frame precisely when the original map gives their difference. -/
theorem transposeChange_iff (R Z : FppfTorsor H) (i : Z ≅ (tensorTorsors L.inverse R).Q)
    (z : W ⟶ Z.X) (l : W ⟶ L.X) (r : W ⟶ R.X) :
    (lift l z ≫ (tensorTorsors L Z).q) ≫ (transposeChange R L Z i).iso.hom = r ↔
      z ≫ i.hom.iso.hom = lift l r ≫ (tensorTorsors L.inverse R).q := by
  let A := tensorTorsors L Z
  let B := tensorTorsors L.inverse R
  let C := tensorTorsors L B.Q
  let e := tensorEquivalence L
  rw [← cancel_mono (e.counitInv.app R).iso.hom, Category.assoc, ← FppfTorsor.Hom.comp_isoHom]
  have hc : transposeChange R L Z i ≫ e.counitInv.app R = A.map C (𝟙 L) i.hom := by
    change (e.functor.map i.hom ≫ e.counit.app R) ≫ e.counitInv.app R = e.functor.map i.hom
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun t => e.functor.map i.hom ≫ t) (e.counitIso_hom_inv_id_app R)).trans
        (Category.comp_id _))
  rw [hc, Category.assoc, A.lift_map, FppfTorsor.Hom.id_isoHom, Category.comp_id,
    tensor_counit L R l r]
  let _ := B.Q.inverseAction
  exact (C.isTwist.pointEquiv l).injective.eq_iff
end Torsor

section Higgs
open scoped HiggsPair
open Langlands.Ngo.Hitchin.HiggsFiber
variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp) {P Q : HiggsFiber X a χ h}
  {W : Over (family X S).left} [IsAffineHom G.X.hom]
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (L : Picard X J a)
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)
local instance : IsAffineHom (H₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
local instance : Flat (H₀).X.hom :=
  inferInstanceAs (Flat (Limits.pullback.snd J.X.hom a.left))
local instance : LocallyOfFinitePresentation (H₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.snd J.X.hom a.left))

private theorem twist_counit (l : W ⟶ L.X) (q : W ⟶ Q.pair.bundle.X) :
    q ≫ onBundle ((twistEquivalence E h L).counitInv.app Q) =
      (Q.twist E L.inverse).rep E L l (Q.rep E L.inverse l q) := by
  let D := productTorsor L.inverse L
  let F := productTorsor L L.inverse
  let s := ((1 : 𝟙_ (Over (family X S).left) ⟶ (H₀).X) ≫ (L.evaluation D).iso.inv) ≫
    (D.braiding F).iso.hom
  change q ≫ onBundle (Q.twistUnit E (I := F.Q) s ≫ Q.twistAssoc E F) = _
  rw [onBundle_comp, ← Category.assoc, comp_twistUnit,
    show toUnit W ≫ s = lift l l ≫ F.q from diagonal_section L D F l, rep_twistAssoc]

private theorem twist_unit (l : W ⟶ L.X) (q : W ⟶ Q.pair.bundle.X) :
    q ≫ onBundle ((twistEquivalence E h L).unit.app Q) =
      (Q.twist E L).rep E L.inverse l (Q.rep E L l q) := by
  let e := twistEquivalence E h L
  have hc := twist_counit E L l (Q.rep E L l q)
  erw [e.counitInv_app_functor Q] at hc
  change Q.rep E L l q ≫ onBundle (twistMap E (𝟙 L) (e.unit.app Q)) = _ at hc
  rw [rep_twistMap, FppfTorsor.Hom.id_isoHom, Category.comp_id] at hc
  let _ := (e.inverse.obj (e.functor.obj Q)).action E
  exact ((e.inverse.obj (e.functor.obj Q)).twistBundle E L).isTwist.pointEquiv l |>.injective hc

/-- Moving the target twist to the source tests a frame using the inverse
target section paired with the source section. -/
theorem twistHom_frame_iff (R : Picard X J a) (D : ContractedProduct L.inverse R)
    (v : P.twist E R ⟶ Q.twist E L) (p : W ⟶ P.pair.bundle.X) (q : W ⟶ Q.pair.bundle.X)
    (r : W ⟶ R.X) (l : W ⟶ L.X) :
    P.rep E R r p ≫ onBundle v = Q.rep E L l q ↔
      P.rep E D.Q (lift l r ≫ D.q) p ≫ onBundle (twistHomEquiv E D P Q v) = q := by
  let e := twistEquivalence E h L
  have hv : twistHomEquiv E D P Q v ≫ e.unit.app Q =
      P.twistAssoc E D ≫ twistMap E (𝟙 L.inverse) v := by
    change (P.twistAssoc E D ≫ twistMap E (𝟙 L.inverse) v ≫ e.unitInv.app Q) ≫ e.unit.app Q = _
    rw [Category.assoc, Category.assoc]
    exact congrArg (fun t => P.twistAssoc E D ≫ t)
      ((congrArg (fun t => twistMap E (𝟙 L.inverse) v ≫ t) (e.unitIso_inv_hom_id_app Q)).trans
        (Category.comp_id _))
  have hm : Mono (onBundle (e.unit.app Q)) := inferInstanceAs (Mono (e.unit.app Q).hom.bundleMap.iso.hom)
  rw [← cancel_mono (onBundle (e.unit.app Q)), Category.assoc, ← onBundle_comp, hv,
    onBundle_comp, ← Category.assoc, rep_twistAssoc, rep_twistMap,
    FppfTorsor.Hom.id_isoHom, Category.comp_id, twist_unit E L l q]
  let _ := (Q.twist E L).action E
  exact ((Q.twist E L).twistBundle E L.inverse).isTwist.pointEquiv l |>.injective.eq_iff.symm

/-- Evaluate the transposed arrow on a frame twisted by a section of the
Picard difference. -/
def shiftedFrame (R : Picard X J a) (v : P.twist E R ⟶ Q.twist E L)
    (p : W ⟶ P.pair.bundle.X) (d : W ⟶ (tensorTorsors L.inverse R).Q.X) :
    W ⟶ Q.pair.bundle.X :=
  P.rep E (tensorTorsors L.inverse R).Q d p ≫
    onBundle (twistHomEquiv E (tensorTorsors L.inverse R) P Q v)

/-- If the arrow after moving the target twist takes the compared loop
frame to the target, the original arrow preserves the two product frames
exactly when the transposed comparison preserves the torsor frames. -/
theorem change_frame_iff {U : V.left.Opens} (he : E.IsRegularOn U)
    (R Z : Picard X J a) (i : Z ≅ (tensorTorsors L.inverse R).Q)
    (v : P.twist E R ⟶ Q.twist E L) (p : W ⟶ P.pair.bundle.X) (q : W ⟶ Q.pair.bundle.X)
    (hp : Set.range (P.fieldAt p).left ⊆ U) (z : W ⟶ Z.X) (r : W ⟶ R.X) (l : W ⟶ L.X)
    (hv : shiftedFrame E L R v p (z ≫ i.hom.iso.hom) = q) :
    P.rep E R r p ≫ onBundle v = Q.rep E L l q ↔
      (lift l z ≫ (tensorTorsors L Z).q) ≫ (transposeChange R L Z i).iso.hom = r := by
  unfold shiftedFrame at hv
  let D := tensorTorsors L.inverse R
  let f := twistHomEquiv E D P Q v
  have hm : Mono (onBundle f) := inferInstanceAs (Mono f.hom.bundleMap.iso.hom)
  rw [twistHom_frame_iff E L R D, transposeChange_iff L R Z i]
  conv_lhs => rhs; rw [← hv]
  rw [cancel_mono]
  exact (rep_injective_left he D.Q p hp).eq_iff.trans eq_comm

end Higgs
end Langlands.Endoscopy.Weighted.LoopPresentation
