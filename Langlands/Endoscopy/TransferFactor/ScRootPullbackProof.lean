import Langlands.Endoscopy.TransferFactor.ScRootPullback
import Langlands.GroupScheme.AlgebraicFundamentalGroupCorootTransport
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.CentralIsogeny.SplitRootDatumProof
import Langlands.GroupScheme.Rational.DerivedRootDatumComparison
import Langlands.GroupScheme.Rational.DerivedTorusCentralComplement
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.SimplyConnected.DerivedCoverSplitTorusProof
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting

/-! # Comparing roots across the simply connected derived cover -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

open AlgebraicFundamentalGroup

universe u

/-- Identify the lifted maximal torus with the geometric preimage, retaining
both projections of its pullback square. -/
private theorem preimage_factor {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)
    {U V : CommGroupScheme (Spec (CommRingCat.of K))}
    {j : U.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj a.derived}
    {i : V.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj a.cover}
    (hi : IsMaximalTorus i) (f : V ⟶ U)
    (e : U ⟶ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    (hπ : i ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map a.covering =
      CommGroupScheme.groupHom f ≫ j)
    (hsq : i ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map a.covering ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map a.derivedInclusion =
      CommGroupScheme.groupHom (f ≫ e) ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) :
    ∃ g : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus ⟶ U,
      (GroupScheme.baseChange (algebraBaseMap F K)).map a.scInclusion ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map a.covering = CommGroupScheme.groupHom g ≫ j ∧
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus = g ≫ e := by
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  let T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus
  have pb := (IsPullback.of_hasPullback (a.covering ≫ a.derivedInclusion) a.inclusion).map B
  rw [← Functor.map_comp] at hsq
  let l : V.toGrp ⟶ T.toGrp := pb.lift i (CommGroupScheme.groupHom (f ≫ e)) hsq
  have hl : l ≫ B.map a.scInclusion = i := pb.lift_fst _ _ _
  have hc : IsClosedSubgroup a.scInclusion :=
    isClosedSubgroup_subgroupIntersectionFst _ a.isMaximal.2.1
  have : IsIso l := hi.2.2 T (B.map a.scInclusion) l a.scPreimage_isTorus.baseChange
    (hc.baseChange _) hl
  let w : V ≅ T := CommGroupScheme.isoOfGroupIso (asIso l)
  have hw : w.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus = f ≫ e :=
    congrArg Additive.ofMul (pb.lift_snd _ _ hsq)
  refine ⟨w.inv ≫ f, ?_, ?_⟩
  · change B.map a.scInclusion ≫ B.map a.covering = (inv l ≫ CommGroupScheme.groupHom f) ≫ j
    rw [Category.assoc, ← hπ, ← hl, ← Category.assoc, IsIso.inv_hom_id_assoc]
  · rw [Category.assoc, ← hw, Iso.inv_hom_id_assoc]

private theorem derived_comparison {k : Type u} [Field k]
    {G D : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom D.X.hom]
    {S U : CommGroupScheme (Spec (CommRingCat.of k))}
    {t : S.toGrp ⟶ G} {j : U.toGrp ⟶ D} {d : D ⟶ G} (e : U ⟶ S)
    (hG : IsConnectedReductive G) (hD : IsConnectedReductive D)
    (hd : IsDerivedSubgroup d) (hi : IsMaximalSplitTorus t) (hj : IsMaximalSplitTorus j)
    (hje : j ≫ d = CommGroupScheme.groupHom e ≫ t)
    {I L : Type u} {P : RootDatum I (characterLattice S) (cocharacterLattice S)}
    {R : RootDatum L (characterLattice U) (cocharacterLattice U)}
    (hP : IsRootDatumOf t P) (hR : IsRootDatumOf j R) :
    ∃ u : I ≃ L, ∀ p, e ≫ P.root p = R.root (u p) ∧ R.coroot (u p) ≫ e = P.coroot p := by
  have := hG.smooth
  have := hD.smooth
  have : Mono t.hom.hom.left := hi.1.2.mono
  have : Finite (weylImage t) := splitTorusWeylImageFinite k G S hi.1.1 t hi.1.2
  let Z := derivedTorusCentralComplement e j t d hG hd hi hj hje hP
  have := Z.flat
  have := Z.surjective
  let m := hP.derivedRootDatumHom e Z.map j t d hje hj.1.1 Z.isSplit Z.isCentral hd hi.1.1 hR
  refine ⟨m.indexEquiv, fun p => ⟨m.root_weightMap_apply P R p, ?_⟩⟩
  have h := m.coroot_coweightMap_apply P R (m.indexEquiv p)
  rw [Equiv.symm_apply_apply] at h
  exact h

set_option maxHeartbeats 900000 in
/-- Character restriction and coroot pushforward through the two maps of
the cover, using the actual base change of the preimage torus. -/
theorem scRootPullback : ScRootPullbackStatement.{u} := by
  intro F K _ _ _ _ G _ hG a _ I J _ _ P Q hP hQ
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hsplit := toriAreSplit_of_isSepClosed K
  have hcov := a.isCover.fieldBaseChange K
  have hGK := hcov.isConnectedReductive
  have := hGK.isAffineHom
  have hD := hcov.isSimplyConnectedCover.isSemisimple.isConnectedReductive
  have hC := hcov.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hD.isAffineHom
  have := a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  have hi := Choice.isMaximalSplitTorus_baseChange (E := K) hG a
  have hiC := a.scInclusion_isMaximalTorus
  have hm := (maximalTorusBaseChange F K a.cover a.scTorus a.scInclusion hiC.1 hiC.2.1).mp hiC
  have hT := isSplitTorus_baseChange_of_isSepClosure (E := K) a.scTorus hiC.1
  obtain ⟨U, j, e, hj, _, hje, V, i, f, hv, hπ, _, hsq, _⟩ :=
    simplyConnectedDerivedCoverSplitTorus K _ _ _ _ _ hcov _ _ hi
  obtain ⟨g, hg, he⟩ := preimage_factor a (hv.isMaximalTorus hsplit) f e hπ hsq
  have hjmax := hj.isMaximalTorus hsplit
  obtain ⟨L, _, R, hR, -⟩ := rootDatumExistence K _ hD U hj.1.1 j hjmax
  obtain ⟨n, hw, hy, -⟩ := centralIsogenyRootDatumHom K _ _ hC hD _ U hT hj.1.1
    _ j hm hjmax _ g hcov.isSimplyConnectedCover.isCentralIsogeny hg J L Q R hQ hR
  obtain ⟨m, hm⟩ := derived_comparison e hGK hD hcov.isDerivedSubgroup hi hj hje hP hR
  refine ⟨m.trans n.indexEquiv, fun p => ⟨?_, ?_⟩⟩
  · change (CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus ≫ P.root p =
      Q.root (n.indexEquiv (m p))
    rw [he, Category.assoc, (hm p).1, ← hw, n.root_weightMap_apply]
  · change Q.coroot (n.indexEquiv (m p)) ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus = P.coroot p
    rw [he, ← Category.assoc, ← hy, n.coroot_coweightMap_apply, Equiv.symm_apply_apply, (hm p).2]

end Langlands.Endoscopy.TransferFactor
