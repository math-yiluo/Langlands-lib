import Langlands.Stabilization.Elliptic.PairRegularity
import Langlands.Stabilization.Elliptic.RegularTransferUnique
import Langlands.GroupScheme.Absolute.SmoothSubgroupPointComparison
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange

/-! # Proof of strong regularity under dual torus comparison -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.MonoidalCategory
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Galois
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace PairLift

private theorem centralizer_of_points {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {H : GroupScheme (Spec (CommRingCat.of k))} (hH : IsConnectedReductive H)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ H)
    (hi : IsMaximalTorus i) (t : rationalPoints T.toGrp)
    (h : ∀ y : rationalPoints H, Commute y (rationalPoints.map i t) ↔
      y ∈ (rationalPoints.map i).range) :
    (H.pointCentralizer (rationalPoints.map i t)).IsRepresentedBy i := by
  let : Smooth H.X.hom := hH.smooth
  let : IsAffineHom H.X.hom := hH.isAffineHom
  let : IsClosedImmersion i.hom.hom.left := hi.2.1
  let : Smooth T.toGrp.X.hom := hi.1.smooth
  have hi' : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨Over.mono_of_mono_left _, rfl⟩
  obtain ⟨C, c, hc, hclosed⟩ := H.pointCentralizer_isClosedRepresentable (rationalPoints.map i t)
  let : IsClosedImmersion c.hom.hom.left := hclosed
  let : IsAffineHom C.X.hom := hclosed.isAffineHom
  let : LocallyOfFiniteType C.X.hom := by
    rw [← Over.w c.hom.hom]
    infer_instance
  let : Smooth C.X.hom := affineCartierSmooth k C inferInstance inferInstance
  refine ⟨hi'.1, (hi'.eq_iff_algClosed_points_of_smooth hc hi.2.1 hclosed).mpr ?_⟩
  apply Subgroup.ext
  intro y
  rw [mem_pointCentralizer]
  have hu : toUnit (Over.mk (𝟙 (Spec (CommRingCat.of k)))) = 𝟙 _ := toUnit_unique _ _
  rw [hu, Category.id_comp]
  exact (h y).symm

variable {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
local notation "K" => AlgebraicClosure F
local notation "β" => algebraBaseMap F (AlgebraicClosure F)
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))

private theorem compare_weyl [NumberField F] {L R : MatrixLGroup Gal(AlgebraicClosure F/F)}
    (M : DualModel F G L) (N : DualModel F H R) (a : Choice F G) (b : Choice F H)
    (f : (TC).obj b.torus ≅ (TC).obj a.torus) (j : ComplexGL R.n →* ComplexGL L.n)
    (hj : ∀ x ∈ R.dual, j x ∈ L.dual)
    (he : ∀ z, j (N.embed b (dualPullback b a f.hom z)) = M.embed a z)
    (d : (TC).obj b.torus ≅ (TC).obj b.torus) (hd : ∃ y, b.IsConjugationComparison K b y d) :
    ∃ g, a.IsConjugationComparison K a g (f.symm ≪≫ d ≪≫ f) := by
  obtain ⟨x, hx, hx'⟩ := (N.compare b b d).mp hd
  refine (M.compare a a _).mpr ⟨j x, hj x hx, fun z => ?_⟩
  rw [← he z, ← map_inv, ← map_mul, ← map_mul, hx', ← he, dualPullback_comp,
    dualPullback_comp]
  simp

private theorem trivial_comparison (r : StrongRepresentative F G)
    (e : (TC).obj r.a.torus ≅ (TC).obj r.a.torus)
    (h : ∃ g, r.a.IsConjugationComparison K r.a g e)
    (ht : rationalPoints.map (CommGroupScheme.groupHom e.hom)
      (baseChangeSectionHom β r.a.torus.toGrp r.t) = baseChangeSectionHom β r.a.torus.toGrp r.t) :
    e.hom = 𝟙 _ := by
  obtain ⟨g, hg⟩ := h
  have hn : IsNormalizingPoint (T := (TC).obj r.a.torus) ((BC).map r.a.inclusion) g e := hg
  have hpt := hn.conj_comp _ (baseChangeSectionHom β r.a.torus.toGrp r.t)
  change (baseChangeSectionHom β r.a.torus.toGrp r.t ≫
    (CommGroupScheme.groupHom e.hom).hom.hom) = _ at ht
  rw [constantPoint_self, ht, ← baseChangeSectionHom_naturality] at hpt
  obtain ⟨τ, hτ⟩ := exists_torus_point_of_commute r g (mul_inv_eq_iff_eq_mul.mp hpt)
  have hinner : (BC).map r.a.inclusion ≫ (((BC).obj G).innerIso g).hom =
      (BC).map r.a.inclusion := by
    rw [← hτ, ← innerIso_hom_comp]
    erw [FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm ((TC).obj r.a.torus) τ]
    exact Category.id_comp _
  unfold Choice.IsConjugationComparison at hg
  rw [hinner] at hg
  let : Mono ((BC).map r.a.inclusion).hom.hom := (r.centralizer.baseChange β).1
  have hid : (CommGroupScheme.groupHom e.hom).hom.hom = 𝟙 _ := by
    rw [← cancel_mono ((BC).map r.a.inclusion).hom.hom, Category.id_comp,
      ← Grp.comp_hom_hom, ← hg]
  have hgrp : CommGroupScheme.groupHom e.hom = 𝟙 _ :=
    hom_ext_points fun _ _ => by rw [hid]; rfl
  exact congrArg Additive.ofMul hgrp

private theorem conjugate_fixes {k : Type} [Field k]
    {S T : CommGroupScheme (Spec (CommRingCat.of k))} (f : S ≅ T) (d : S ≅ S)
    (t : rationalPoints S.toGrp) (u : rationalPoints T.toGrp)
    (ht : rationalPoints.map (CommGroupScheme.groupHom f.hom) t = u)
    (hd : rationalPoints.map (CommGroupScheme.groupHom d.hom) t = t) :
    rationalPoints.map (CommGroupScheme.groupHom (f.symm ≪≫ d ≪≫ f).hom) u = u := by
  subst u
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
  change t ≫ (CommGroupScheme.groupHom d.hom).hom.hom = t at hd
  change (t ≫ (CommGroupScheme.groupHom f.hom).hom.hom) ≫
    (CommGroupScheme.groupHom (f.inv ≫ d.hom ≫ f.hom)).hom.hom =
    t ≫ (CommGroupScheme.groupHom f.hom).hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom]
  change t ≫ (CommGroupScheme.groupHom (f.hom ≫ f.inv ≫ d.hom ≫ f.hom)).hom.hom = _
  rw [Iso.hom_inv_id_assoc]
  change t ≫ (CommGroupScheme.groupHom d.hom ≫ CommGroupScheme.groupHom f.hom).hom.hom = _
  rw [Grp.comp_hom_hom, ← Category.assoc, hd]

private theorem normalizer_fixes {k : Type} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ H)
    (hi : IsMaximalTorus i) (t : rationalPoints T.toGrp)
    (y : rationalPoints H) (d : T ≅ T) (hn : IsNormalizingPoint i y d)
    (hc : Commute y (rationalPoints.map i t)) :
    rationalPoints.map (CommGroupScheme.groupHom d.hom) t = t := by
  let : IsClosedImmersion i.hom.hom.left := hi.2.1
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  have hpt := hn.conj_comp _ t
  rw [constantPoint_self] at hpt
  apply (cancel_mono i.hom.hom).mp
  exact hpt.symm.trans (mul_inv_eq_iff_eq_mul.mpr hc.eq)

end PairLift

/-- The dual comparison carries a Weyl stabilizer to the trivial stabilizer
of a strongly regular element. Apply the geometric Weyl criterion and Cartier smoothness. -/
theorem pairRegularity : PairRegularityStatement := by
  intro hreg F _ _ G H L R M N hH r b
  dsimp only
  intro f j hj he t ht
  let : Smooth H.X.hom := hH.smooth
  let : IsAffineHom H.X.hom := hH.isAffineHom
  let C := GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
  let T := (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj b.torus
  let i : T.toGrp ⟶ C.obj H := C.map b.inclusion
  have hC : IsConnectedReductive (C.obj H) := hH.baseChange_toAlgebraicClosure
  have hi : IsMaximalTorus i := (maximalTorusBaseChange F (AlgebraicClosure F) H b.torus
    b.inclusion b.isMaximal.1 b.isMaximal.2.1).mp b.isMaximal
  have hs : IsSplitTorus T.toGrp := hi.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  apply PairLift.centralizer_of_points hC i hi t
  apply hreg.1 _ hC T i hs hi t
  intro y hy hc
  have hn : y ∈ normalizerPoints i := by
    rw [(normalizerPointsInfiniteField _ _ hC T i ⟨hs, hi.2.1⟩).1]
    exact hy
  obtain ⟨d, hd⟩ := hn
  have hfix := PairLift.normalizer_fixes i hi t y d hd hc
  have hd' := PairLift.compare_weyl M N r.a b f j hj he d ⟨y, hd⟩
  have hid := PairLift.trivial_comparison r _ hd' (PairLift.conjugate_fixes f d t _ ht hfix)
  have heq : d.hom = 𝟙 _ := by
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom] at hid
    have hh := congrArg (fun q => f.hom ≫ q ≫ f.inv) hid
    simpa using hh
  have hcent : y ∈ centralizerPoints i := by
    unfold IsNormalizingPoint at hd
    rw [heq] at hd
    exact hd
  have hm := centralizerPoints_le_torusCentralizer i hcent
  rw [maximalTorusCentralizer _ _ hC T i hi] at hm
  exact hm

end Langlands.Stabilization.Elliptic
