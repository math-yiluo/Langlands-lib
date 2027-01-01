import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairExistence
import Langlands.Stabilization.Elliptic.GaloisTransfer.PairTorusComparisonProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.PairTorusDescentProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferReduction
import Langlands.Stabilization.Elliptic.GaloisTripleProof
import Langlands.Stabilization.Elliptic.AdmissibleGaloisTwist
import Langlands.Stabilization.Elliptic.StrongRepresentativeDescent
import Langlands.Stabilization.Elliptic.PairRegularityProof
import Langlands.Stabilization.Elliptic.PairEllipticityProof
import Langlands.Stabilization.Elliptic.PairDatumProof
import Langlands.Stabilization.Elliptic.DualModelCentreProof
import Langlands.Endoscopy.TwistedTransferFactor.StrongRegularityProof
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Descent.ClosedSubgroups
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Torus.SplittingAssembly

/-! # Existence of a triple and endoscopic class in Kottwitz's Lemma 9.7 -/

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open _root_.CategoryTheory.CartesianMonoidalCategory
open GroupScheme.AlgebraicFundamentalGroup Endoscopy.Generic Endoscopy.Parameter
open DualRealization (choiceOfTorus)
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
local notation "K" => AlgebraicClosure F

/-- Descend the prescribed geometric torus, transporting its dual comparison
through the conjugacy supplied by descent. -/
private theorem rational_torus (M : DualModel F G L) (a : Choice F G)
    (A : GaloisEllipticTriple F L) (ha : (M.embed a).range ≤ A.D.dual)
    (hlift : ∀ σ : Gal(AlgebraicClosure F/F), ∃ g : ComplexGL L.n, (g, σ) ∈ A.D.group ∧
      ∀ z, g * M.embed a z * g⁻¹ = M.embed a (PairLift.act a σ z)) :
    ∃ (i : a.torus.toGrp ⟶ A.H) (hi : IsMaximalTorus i) (x : ComplexGL L.n),
      x ∈ A.D.dual ∧ AdmissibleVia M A
        (choiceOfTorus A.quasiSplit.isConnectedReductive a.torus i hi) a (Iso.refl _) x := by
  have hH := A.quasiSplit.isConnectedReductive
  let : IsAffineHom A.H.X.hom := hH.isAffineHom
  let : Smooth A.H.X.hom := hH.smooth
  let β := algebraBaseMap F K
  let C := GroupScheme.baseChange β
  let T := CommGroupScheme.baseChange β
  obtain ⟨d, hd, _⟩ := DualRealization.exists_basedPinning A.quasiSplit
  let b := choiceOfTorus hH d.torus d.inclusion hd
  obtain ⟨f, x, hx, hf, hstable⟩ := pairTorusComparison M a A ha hlift b
  have hs := DualRealization.isSplitTorus_algebraicClosure a.torus a.isMaximal.1
  obtain ⟨i, g, hg⟩ := pairTorusDescent A.quasiSplit d a.torus hs f.symm (by
    intro σ
    obtain ⟨n, hn⟩ := hstable σ
    refine ⟨n, ?_⟩
    have he : (GaloisConj.iso σ f).inv = galoisHomTransport σ f.inv := by
      simp only [GaloisConj.iso, descentConj, Iso.trans_inv, Iso.symm_inv,
        Functor.mapIso_inv, Category.assoc]
      rfl
    change C.map d.inclusion ≫ ((C.obj A.H).innerIso n).hom =
      CommGroupScheme.groupHom (f.hom ≫ (GaloisConj.iso σ f).inv) ≫ C.map d.inclusion at hn
    rw [he] at hn
    exact hn)
  have hiK : IsMaximalTorus (T := T.obj a.torus) (C.map i) := by
    rw [hg]
    exact IsMaximalTorus.iso_comp (T' := T.obj a.torus) (T := T.obj d.torus)
      (AdmissibleGaloisTwist.groupIso f.symm)
      (d.isMaximalTorus.comp_iso ((C.obj A.H).innerIso g))
  have hi : IsMaximalTorus i := by
    let : IsAffine a.torus.X.left := SplittingAssembly.isAffine_of_isTorus _ a.isMaximal.1
    let : IsAffine A.H.X.left := isAffine_of_isAffineHom A.H.X.hom
    let : Flat β := (fieldExtension_fpqc F K).2.1
    let : Surjective β := (fieldExtension_fpqc F K).1
    exact IsMaximalTorus.of_baseChange
      (IsClosedSubgroup.of_baseChange_of_isAffine β hiK.2.1) hiK
  let c := choiceOfTorus hH a.torus i hi
  have hbc : b.IsConjugationComparison K c g f := by
    change C.map d.inclusion ≫ ((C.obj A.H).innerIso g).hom =
      CommGroupScheme.groupHom f.hom ≫ C.map i
    rw [hg]
    exact ((AdmissibleGaloisTwist.groupIso f).hom_inv_id_assoc _).symm
  obtain ⟨y, hy, hy'⟩ := (A.model.compare b c f).mp ⟨g, hbc⟩
  rw [A.dual_eq] at hy
  have hxy := A.D.dual.mul_mem hx hy
  refine ⟨i, hi, x * y, hxy, A.D.le hxy, fun z => ?_⟩
  change x * y * A.model.embed c (dualPullback c a (𝟙 _) z) * (x * y)⁻¹ = M.embed a z
  calc
    _ = x * (y * A.model.embed c (dualPullback c a (𝟙 _) z) * y⁻¹) * x⁻¹ := by group
    _ = M.embed a z := by rw [hy', dualPullback_comp, Category.comp_id]; exact hf.2 z

omit [NumberField F] in
/-- Reflect the geometric equality of centralizers on all test schemes. -/
private theorem descend_centralizer {H : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) (b : Choice F H) (t : SectionPoints F b.torus.toGrp)
    (h : let β := algebraBaseMap F K
         let C := GroupScheme.baseChange β
         ((C.obj H).pointCentralizer (rationalPoints.map (C.map b.inclusion)
           (baseChangeSectionHom β b.torus.toGrp t))).IsRepresentedBy (C.map b.inclusion)) :
    (H.pointCentralizer (rationalPoints.map b.inclusion t)).IsRepresentedBy b.inclusion := by
  let β := algebraBaseMap F K
  let : Flat β := (fieldExtension_fpqc F K).2.1
  let : Surjective β := (fieldExtension_fpqc F K).1
  let : QuasiCompact β := (fieldExtension_fpqc F K).2.2
  let : IsAffineHom H.X.hom := hH.isAffineHom
  have hr : (SubgroupFunctor.range b.inclusion).IsRepresentedBy b.inclusion :=
    ⟨b.isMaximal.2.1.mono_overHom, rfl⟩
  obtain ⟨_, _, hc, _⟩ := H.pointCentralizer_isClosedRepresentable
    (rationalPoints.map b.inclusion t)
  refine ⟨hr.1, SubgroupFunctor.eq_of_isRepresentedBy_baseChange_eq β hr hc ?_⟩
  rw [← (hr.baseChange β).2, pointCentralizer_baseChange]
  change SubgroupFunctor.range _ = ((GroupScheme.baseChange β).obj H).pointCentralizer
    ((baseChangeBasePointsEquiv β H).symm
      (toUnit (Over.mk β) ≫ (t ≫ b.inclusion.hom.hom)))
  rw [baseChangeBasePointsEquiv_symm_toUnit, baseChangeSectionHom_naturality]
  exact h.2

/-- Construct the representative on the descended torus, then compare it
with the representative chosen by the stable class. Both conjugators lie
in the endoscopic dual group. -/
private theorem realizing_class (M : DualModel F G L) (hG : IsConnectedReductive G)
    (r : StrongRepresentative F G) (A : GaloisEllipticTriple F L)
    (ha : (M.embed r.a).range ≤ A.D.dual)
    (hlift : ∀ σ : Gal(AlgebraicClosure F/F), ∃ g : ComplexGL L.n, (g, σ) ∈ A.D.group ∧
      ∀ z, g * M.embed r.a z * g⁻¹ = M.embed r.a (PairLift.act r.a σ z)) :
    ∃ (z : StrongClass F A.H) (f : z.rep.a.torus ≅ r.a.torus) (w : ComplexGL L.n),
      rationalPoints.map (CommGroupScheme.groupHom f.hom) z.rep.t = r.t ∧
      w ∈ A.D.dual ∧ AdmissibleVia M A z.rep.a r.a
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f) w := by
  let β := algebraBaseMap F K
  let T := CommGroupScheme.baseChange β
  have hH := A.quasiSplit.isConnectedReductive
  obtain ⟨i, hi, x, hx, hadm⟩ := rational_torus M r.a A ha hlift
  let b := choiceOfTorus hH r.a.torus i hi
  let j := (MulAut.conj x).toMonoidHom
  have hj : ∀ y ∈ A.galoisL.dual, j y ∈ L.dual := by
    intro y hy
    rw [A.dual_eq] at hy
    exact L.dual.mul_mem (L.dual.mul_mem hadm.1 (A.D.le hy)) (L.dual.inv_mem hadm.1)
  have hE : IsEllipticTorus b := by
    apply pairEllipticity M A.model hH r.a b (fun v => (dualModelCentre M hG r.a v).mpr)
      (Iso.refl _) j (MulAut.conj x).injective hj _ r.elliptic
    intro v
    rw [Iso.refl_hom, CategoryTheory.Functor.map_id]
    exact hadm.2 v
  have hC : (A.H.pointCentralizer (rationalPoints.map b.inclusion r.t)).IsRepresentedBy
      b.inclusion := by
    apply descend_centralizer hH b r.t
    apply pairRegularity Endoscopy.TwistedTransferFactor.strongRegularity M A.model hH r b
      (Iso.refl _) j hj hadm.2
    change baseChangeSectionHom β r.a.torus.toGrp r.t ≫ 𝟙 _ =
      baseChangeSectionHom β r.a.torus.toGrp r.t
    rw [Category.comp_id]
  let q : StrongRepresentative F A.H := ⟨b, r.t, hE, hC⟩
  let z : StrongClass F A.H := ⟨q.stable, q, rfl⟩
  obtain ⟨f, g, hft, hcmp⟩ := strongRepresentativeDescent z.rep q z.property.choose_spec
  obtain ⟨y, hy, hconj⟩ := (A.model.compare z.rep.a b (T.mapIso f)).mp ⟨g, hcmp⟩
  rw [A.dual_eq] at hy
  have hw := A.D.dual.mul_mem hx (A.D.dual.inv_mem hy)
  refine ⟨z, f, x * y⁻¹, hft, hw, A.D.le hw, fun v => ?_⟩
  have hv : x * A.model.embed b v * x⁻¹ = M.embed r.a v := by
    have he := hadm.2 v
    change x * A.model.embed b (dualPullback r.a r.a (𝟙 _) v) * x⁻¹ = _ at he
    rw [dualPullback_id] at he
    exact he
  change x * y⁻¹ * A.model.embed z.rep.a (dualPullback z.rep.a b (T.mapIso f).hom v) *
    (x * y⁻¹)⁻¹ = M.embed r.a v
  rw [← hconj, ← hv]
  group

/-- Construct the datum, realize it by a triple and use the prescribed
Kottwitz lift to identify the image of its endoscopic element. -/
theorem endoscopicPairExistence : EndoscopicPairExistenceStatement := by
  intro F _ _ G L M hqs _ p
  have hG := hqs.isConnectedReductive
  let r := p.1.rep
  obtain ⟨D, u, hu, hs, ha, hlift⟩ := pairDatum M r.a r.elliptic
    (fun v => (dualModelCentre M hG r.a v).mpr) p.2
  obtain ⟨A, rfl⟩ := ((galoisEllipticTriple hqs ⟨M⟩).1 D).2
  obtain ⟨z, f, w, hft, hw, hadm⟩ := realizing_class M hG r A ha hlift
  have him : HasStrongImage M A z.rep := by
    let β := algebraBaseMap F (AlgebraicClosure F)
    let T := CommGroupScheme.baseChange β
    refine ⟨r.a, T.mapIso f, w, hadm, ?_⟩
    have he : rationalPoints.map (CommGroupScheme.groupHom (T.mapIso f).hom)
        (baseChangeSectionHom β z.rep.a.torus.toGrp z.rep.t) =
        baseChangeSectionHom β r.a.torus.toGrp r.t := by
      rw [← hft]
      exact (baseChangeSectionHom_naturality β (CommGroupScheme.groupHom f.hom) z.rep.t).symm
    dsimp only
    rw [he]
    have hc := StrongDescent.isRepresentedBy_baseChange r
    unfold StrongRepresentative.element at hc
    change (((GroupScheme.baseChange β).obj G).pointCentralizer
      (baseChangeSectionHom β G (r.t ≫ r.a.inclusion.hom.hom))).IsRepresentedBy _ at hc
    rw [baseChangeSectionHom_naturality] at hc
    exact hc
  refine ⟨A, ⟨z, him⟩, f, w, u, hft, hadm, ?_, hu⟩
  change w * A.sDual * w⁻¹ = M.embed r.a u
  rw [← A.s_comm_of_mem hw, mul_inv_cancel_right]
  exact hs

end Langlands.Stabilization.Elliptic.GaloisTransfer
