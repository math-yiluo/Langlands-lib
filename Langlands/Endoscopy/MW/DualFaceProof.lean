import Langlands.Endoscopy.MW.DualFace
import Langlands.Endoscopy.Weighted.DiagramStandardLeviProof
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof

/-! # Realizing the dual face as a cocharacter centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace DualFace

private theorem indexEquiv {I J S : Type} (a : I ↪ S) (b : J ↪ S)
    (h : Set.range a = Set.range b) : ∃ e : I ≃ J, ∀ i, b (e i) = a i := by
  let e := (Equiv.ofInjective a a.injective).trans
    ((Set.equivOfEq h).trans (Equiv.ofInjective b b.injective).symm)
  exact ⟨e, fun i => congrArg Subtype.val ((Equiv.ofInjective b b.injective).apply_symm_apply
    ((Set.equivOfEq h) ((Equiv.ofInjective a a.injective) i)))⟩

private theorem compare (D P : BasedDatum.{0,0,0}) (push : D.Y ≃ₗ[ℤ] P.Y) (pull : P.X ≃ₗ[ℤ] D.X)
    (index : D.I ↪ P.I) (hpair : ∀ x y, D.datum.toLinearMap (pull x) y = P.datum.toLinearMap x (push y))
    (hroots : ∀ i, pull (P.datum.root (index i)) = D.datum.root i)
    (hcoroots : ∀ i, push (D.datum.coroot i) = P.datum.coroot (index i))
    {J : Type}
    (Q : RootDatum J (characterLattice (Tk (X := P.Y) ℂ))
      (cocharacterLattice (Tk (X := P.Y) ℂ)))
    (hq : Q.toLinearMap = latticePairing (Tk (X := P.Y) ℂ))
    (E : SameTorusRootDatumEmbedding (chevDatum ℂ P.datum.flip) Q)
    (him : Set.range index = Set.range E.index) :
    ∃ e : RootPairing.Equiv D.datum.flip Q,
      ∀ y : D.Y, e.weightMap y = charOf ℂ (push y) := by
  let u : D.Y ≃ₗ[ℤ] characterLattice (Tk (X := P.Y) ℂ) :=
    push.trans (charEquiv ℂ (X := P.Y)).toIntLinearEquiv
  let v := (cocharEquiv ℂ P.datum.flip).symm.trans pull
  have hu (y) : u y = charOf ℂ (push y) := charEquiv_apply ℂ _
  obtain ⟨e, he⟩ := indexEquiv index E.index him
  have hp : ∀ z y, Q.toLinearMap (u y) z = D.datum.flip.toLinearMap y (v z) := by
    intro z y
    obtain ⟨x, rfl⟩ := (cocharEquiv ℂ P.datum.flip).surjective z
    rw [hu, hq, latticePairing_charOf_cocharEquiv]
    simp only [v, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact (hpair x y).symm
  have hr (i) : u (D.datum.coroot i) = Q.root (e i) := by
    rw [hu, hcoroots, ← E.root_eq, he, chevDatum_root]
    rfl
  have hc (i) : v (Q.coroot (e i)) = D.datum.root i := by
    rw [← E.coroot_eq, he, chevDatum_coroot]
    simp only [v, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact hroots i
  refine ⟨{ weightMap := u.toLinearMap
            coweightMap := v.toLinearMap
            indexEquiv := e
            weight_coweight_transpose := ?_
            root_weightMap := ?_
            coroot_coweightMap := ?_
            bijective_weightMap := u.bijective
            bijective_coweightMap := v.bijective }, hu⟩
  · ext z y
    exact hp z y
  · funext i
    exact hr i
  · funext i
    obtain ⟨k, rfl⟩ := e.surjective i
    change v (Q.coroot (e k)) = D.datum.root (e.symm (e k))
    rw [Equiv.symm_apply_apply, hc]

private theorem torusPoints (D P : BasedDatum.{0,0,0}) (push : D.Y ≃ₗ[ℤ] P.Y)
    (e : (complexPin D).torus ≅ (complexPin P).torus)
    (he : ∀ y : D.Y, e.inv ≫ charOf ℂ y = charOf ℂ (push y))
    (t : DualTorus D) :
    dualTorusSections D t ≫ (CommGroupScheme.groupHom e.hom).hom.hom =
      dualTorusSections P (t.comp push.symm.toAddEquiv.toAddMonoidHom.toMultiplicative) := by
  have hh (y : P.Y) : e.hom ≫ charOf ℂ y = charOf ℂ (push.symm y) := by
    apply (Iso.eq_inv_comp e).mp
    rw [he, LinearEquiv.apply_symm_apply]
  apply (torusPointsEquiv (X := P.Y) ℂ _).injective
  apply MonoidHom.ext
  intro y
  have h := congrArg (fun m => (CommGroupScheme.groupHom m).hom.hom) (hh y.toAdd)
  change (CommGroupScheme.groupHom e.hom).hom.hom ≫
    (CommGroupScheme.groupHom (charOf ℂ y.toAdd)).hom.hom = _ at h
  refine (gmPoints_charOf ℂ y.toAdd _ (dualTorusSections D t ≫
    (CommGroupScheme.groupHom e.hom).hom.hom)).symm.trans ?_
  erw [Category.assoc, h, gmPoints_charOf]
  simp only [dualTorusSections, MulEquiv.trans_apply]
  erw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  rfl

private theorem realize (D P : BasedDatum.{0,0,0}) (u : D.Y ≃ₗ[ℤ] P.Y)
    {M : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom M.X.hom]
    (hM : IsConnectedReductive M) (t : (Tk (X := P.Y) ℂ).toGrp ⟶ M)
    (ht : IsMaximalTorus t) {J : Type} [Finite J]
    (Q : RootDatum J (characterLattice (Tk (X := P.Y) ℂ))
      (cocharacterLattice (Tk (X := P.Y) ℂ)))
    (hQ : IsRootDatumOf t Q) (hr : Q.IsReduced)
    (a : RootPairing.Equiv D.datum.flip Q) (ha : ∀ y, a.weightMap y = charOf ℂ (u y)) :
    ∃ (c : complexDual D ≅ M) (e : (complexPin D).torus ≅ (complexPin P).torus),
      dualTorusInclusion D ≫ c.hom = CommGroupScheme.groupHom e.hom ≫ t ∧
      ∀ y : D.Y, e.inv ≫ charOf ℂ y = charOf ℂ (u y) := by
  classical
  let b := splitDatumEquiv (dualDatum D) ℂ
  let g := a.comp b
  let B := (complexPin D).base.map g
  have hT := (complexPin P).isSplitTorus
  let q : SplitPinning M := {
    isConnectedReductive := hM
    torus := Tk (X := P.Y) ℂ
    inclusion := t
    isSplitTorus := hT
    isMaximalTorus := ht
    rootIndex := J
    rootDatum := Q
    isRootDatum := hQ
    isReduced := hr
    base := B
    pinning := RootPinning.ofSplitMaximalTorus hM hT _ ht Q hQ B }
  have hb : ∀ i, i ∈ (complexPin D).base.support ↔ g.indexEquiv i ∈ q.base.support := by
    intro i
    change i ∈ (complexPin D).base.support ↔ g.indexEquiv i ∈ ((complexPin D).base.map g).support
    have hs := RootPairing.Base.support_map_eq (complexPin D).base g
    rw [hs]
    simp only [Finset.mem_image]
    constructor
    · exact fun hi => ⟨i, hi, rfl⟩
    · rintro ⟨k, hk, hki⟩
      exact g.indexEquiv.injective hki ▸ hk
  let c := (complexPin D).isoOfRootDatumEquiv q g hb
  refine ⟨c.groupIso, c.torusIso, c.square, fun y => ?_⟩
  have he := DFunLike.congr_fun
    ((complexPin D).isoOfRootDatumEquiv_character q g hb) (charOf ℂ y)
  have hy : b.weightMap (charOf ℂ y) = y :=
    (basedChevGroup ℂ (dualDatum D).datum (dualDatum D).base).splitPinningEquiv_weightMap_charOf y
  change c.torusIso.inv ≫ charOf ℂ y = a.weightMap (b.weightMap (charOf ℂ y)) at he
  exact he.trans (by rw [hy, ha])

private theorem precompose {S : Scheme} {H H' G : GroupScheme S}
    {A : SubgroupFunctor G} {i : H ⟶ G} (hi : A.IsRepresentedBy i) (c : H' ≅ H) :
    A.IsRepresentedBy (c.hom ≫ i) := by
  refine ⟨?_, by rw [SubgroupFunctor.range_iso_comp]; exact hi.2⟩
  have : Mono i.hom.hom := hi.1
  have : IsIso c.hom.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso c).hom)
  change Mono (c.hom.hom.hom ≫ i.hom.hom)
  infer_instance

private theorem centralizer (P : BasedDatum.{0,0,0}) (x : P.X) :
    ∃ (M : GroupScheme (Spec (CommRingCat.of ℂ))) (_ : IsAffineHom M.X.hom)
      (j : M ⟶ complexDual P) (t : (Tk (X := P.Y) ℂ).toGrp ⟶ M),
      (Dynamic.centralizer (dualCocharacter P x)).IsRepresentedBy j ∧
      t ≫ j = dualTorusInclusion P ∧ IsConnectedReductive M ∧ IsMaximalTorus t ∧
      ∃ (J : Type) (_ : Finite J) (Q : RootDatum J (characterLattice (Tk (X := P.Y) ℂ))
        (cocharacterLattice (Tk (X := P.Y) ℂ))), IsRootDatumOf t Q ∧ Q.IsReduced ∧
        ∃ E : SameTorusRootDatumEmbedding (chevDatum ℂ P.datum.flip) Q,
          Set.range E.index = {i | P.datum.coroot' i x = 0} := by
  let i := dualTorusInclusion P
  let z := cocharEquiv ℂ P.datum.flip x
  let χ := dualCocharacter P x
  have hG := (complexPin P).isConnectedReductive
  have hT := (complexPin P).isSplitTorus
  have hi : IsMaximalTorus i := (complexPin P).isMaximalTorus
  have hP : IsRootDatumOf i (chevDatum ℂ P.datum.flip) := (complexPin P).isRootDatum
  have := hG.isAffineHom
  have := hG.smooth
  have : IsAffine (complexDual P).X.left := isAffine_of_isAffineHom (complexDual P).X.hom
  let j := Dynamic.Affine.centralizerHom χ
  have hj := Dynamic.Affine.isRepresentedBy_centralizerHom χ
  have hc := Dynamic.Affine.isClosedSubgroup_centralizerHom χ
  let M := Dynamic.Affine.centralizerScheme χ
  have hM := dynamicCentralizerReductive ℂ _ hG χ M j hc hj
  have := hM.isAffineHom
  have := hM.smooth
  let t := hj.liftOfLE i (range_le_centralizer_groupHom_comp i z)
  have ht : t ≫ j = i := hj.liftOfLE_comp _ _
  have hm : IsMaximalTorus t := IsMaximalTorus.of_comp hc (by rw [ht]; exact hi)
  obtain ⟨J, hJ, Q, hQ, hr⟩ := rootDatumExistence ℂ M hM _ hT t hm
  have hroots := relativeRoots_centralizer_factor dynamicLie i t j ht z hj
  let E := hP.coweightSubgroupRootEmbedding hQ j ht hT hi.2.1 z hroots
  refine ⟨M, hM.isAffineHom, j, t, hj, ht, hM, hm, J, hJ, Q, hQ, hr, E, ?_⟩
  have him := E.range_index_eq _ (hP.root_range_eq_coweight_zero hQ z hroots)
  rw [him]
  ext a
  change (chevDatum ℂ P.datum.flip).toLinearMap ((chevDatum ℂ P.datum.flip).root a) z = 0 ↔ _
  rw [chevDatum_root, hP.1, latticePairing_charOf_cocharEquiv]
  rfl

end DualFace

open DualFace

/-- The dual face construction only uses an identification of paired lattices with
compatible roots and coroots and the prescribed zero set. -/
theorem DualFace.ofLattices (D P : BasedDatum.{0,0,0}) (push : D.Y ≃ₗ[ℤ] P.Y) (pull : P.X ≃ₗ[ℤ] D.X)
    (index : D.I ↪ P.I) (hpair : ∀ x y, D.datum.toLinearMap (pull x) y = P.datum.toLinearMap x (push y))
    (hroots : ∀ i, pull (P.datum.root (index i)) = D.datum.root i)
    (hcoroots : ∀ i, push (D.datum.coroot i) = P.datum.coroot (index i))
    (x : P.X) (hx : Set.range index = {i | P.datum.coroot' i x = 0}) :
    ∃ (j : complexDual D ⟶ complexDual P) (e : (complexPin D).torus ≅ (complexPin P).torus),
      IsClosedSubgroup j ∧ (Dynamic.centralizer (dualCocharacter P x)).IsRepresentedBy j ∧
      dualTorusInclusion D ≫ j = CommGroupScheme.groupHom e.hom ≫ dualTorusInclusion P ∧
      (∀ y : D.Y, e.inv ≫ charOf ℂ y = charOf ℂ (push y)) ∧
      ∀ t : DualTorus D, dualSection D t ≫ j.hom.hom =
        dualSection P (t.comp push.symm.toAddEquiv.toAddMonoidHom.toMultiplicative) := by
  obtain ⟨M, ha, i, t, hi, ht, hM, hmax, J, hJ, Q, hQ, hr, E, him⟩ :=
    DualFace.centralizer P x
  have hrange : Set.range index = Set.range E.index := by
    rw [hx, him]
  obtain ⟨a, ha'⟩ := DualFace.compare D P push pull index hpair hroots hcoroots Q hQ.1 E hrange
  obtain ⟨c, e, hc, he⟩ := realize D P push hM t hmax Q hQ hr a ha'
  let j := c.hom ≫ i
  have hj := precompose hi c
  have hG := (complexPin P).isConnectedReductive
  have := hG.isAffineHom
  have : IsAffine (complexDual P).X.left := isAffine_of_isAffineHom (complexDual P).X.hom
  have hs : dualTorusInclusion D ≫ j =
      CommGroupScheme.groupHom e.hom ≫ dualTorusInclusion P := by
    rw [show j = c.hom ≫ i from rfl, ← Category.assoc, hc, Category.assoc, ht]
  refine ⟨j, e, Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ hj,
    hj, hs, he, ?_⟩
  intro z
  have h := congrArg (fun m => m.hom.hom) hs
  change (dualTorusInclusion D).hom.hom ≫ j.hom.hom =
    (CommGroupScheme.groupHom e.hom).hom.hom ≫ (dualTorusInclusion P).hom.hom at h
  change (dualTorusSections D z ≫ (dualTorusInclusion D).hom.hom) ≫ j.hom.hom = _
  rw [Category.assoc, h, ← Category.assoc, torusPoints D P push e he]
  rfl

theorem dualFace : DualFaceStatement := by
  intro F K _ _ _ p r ν f x hx
  apply DualFace.ofLattices r.datum p.datum f.push f.pull f.index f.pairing f.roots f.coroots x
  rw [f.image]
  exact Set.ext fun k => (hx k).symm

end Langlands.Endoscopy.MW
