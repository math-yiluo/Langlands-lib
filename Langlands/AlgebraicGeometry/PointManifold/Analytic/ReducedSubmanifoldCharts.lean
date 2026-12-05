import Langlands.AlgebraicGeometry.ClosedRationalPoints
import Langlands.AlgebraicGeometry.PointManifold.Analytic.ClosedImageDependence
import Langlands.AlgebraicGeometry.PointManifold.ReducedSubmanifoldStatement
import Langlands.AlgebraicGeometry.PointManifold.StandardSmoothNeighborhoods

/-! # Affine charts of the reduced closed subscheme

The vanishing ideal of a closed set in a complex scheme locally of finite type can be tested
on its complex points. The affine gluing construction for an ideal sheaf then converts
standard smoothness of a localized quotient into a smooth open neighborhood in the closed
subscheme. These charts give the smooth neighborhoods used in `reducedSubmanifoldSmooth`.
-/

noncomputable section

open CategoryTheory Set Topology
open _root_.AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

variable {T : Over (Spec (CommRingCat.of ℂ))} {W : T.left.Opens}

set_option backward.isDefEq.respectTransparency false in
/-- On an affine open over `ℂ`, membership in the ideal of a closed subset is equivalent
to vanishing at all rational points of the subset in that open. -/
theorem mem_vanishingIdeal_iff_coordValue_eq_zero [LocallyOfFiniteType T.hom]
    (hW : IsAffineOpen W) (C : TopologicalSpace.Closeds T.left)
    (c : AffineCoordinateRing ℂ (openOver ℂ T W)) :
    c ∈ ((Scheme.IdealSheafData.vanishingIdeal C).ideal ⟨W, hW⟩).map
        (sectionsCoordEquiv W).toRingHom ↔
      ∀ p : RationalPoint ℂ T, p.left (IsLocalRing.closedPoint ℂ) ∈ C →
        p.left (IsLocalRing.closedPoint ℂ) ∈ W → coordValue W c p = 0 := by
  classical
  let f := (sectionsCoordEquiv W).symm c
  have hbasic (z : Spec Γ(T.left, W)) :
      hW.fromSpec z ∈ T.left.basicOpen f ↔ f ∉ z.asIdeal := by
    change z ∈ hW.fromSpec ⁻¹ᵁ T.left.basicOpen f ↔ _
    rw [hW.fromSpec_preimage_basicOpen]
    exact PrimeSpectrum.mem_basicOpen _ _
  have hmem : c ∈ ((Scheme.IdealSheafData.vanishingIdeal C).ideal ⟨W, hW⟩).map
      (sectionsCoordEquiv W).toRingHom ↔
      ∀ z : Spec Γ(T.left, W), hW.fromSpec z ∈ C → f ∈ z.asIdeal := by
    erw [Ideal.map_comap_of_equiv (sectionsCoordEquiv W), Ideal.mem_comap,
      Scheme.IdealSheafData.vanishingIdeal_ideal,
      PrimeSpectrum.mem_vanishingIdeal]
    rfl
  rw [hmem]
  constructor
  · intro h p hpC hpW
    by_contra hp
    have hpD := (mem_basicOpen_iff_localValue_ne_zero f p).mpr hp
    obtain ⟨z, hz⟩ : p.left (IsLocalRing.closedPoint ℂ) ∈ range hW.fromSpec :=
      hW.range_fromSpec.symm ▸ hpW
    exact (hbasic z).mp (hz.symm ▸ hpD) (h z (hz.symm ▸ hpC))
  · intro h z hz
    by_contra hne
    have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
    have hloc : IsLocallyClosed ((C : Set T.left) ∩ T.left.basicOpen f) :=
      C.isClosed.isLocallyClosed.inter (T.left.basicOpen f).isOpen.isLocallyClosed
    have hn : ((C : Set T.left) ∩ T.left.basicOpen f).Nonempty :=
      ⟨hW.fromSpec z, hz, (hbasic z).mpr hne⟩
    obtain ⟨y, ⟨hyC, hyD⟩, hyc⟩ := nonempty_inter_closedPoints hn hloc
    obtain ⟨p, hp⟩ := ClosedRationalPoints.exists_rationalPoint_of_isClosed (X := T) y hyc
    have hpC : p.left (IsLocalRing.closedPoint ℂ) ∈ C := hp.symm ▸ hyC
    have hpD : p.left (IsLocalRing.closedPoint ℂ) ∈ T.left.basicOpen f := hp.symm ▸ hyD
    exact (mem_basicOpen_iff_localValue_ne_zero f p).mp hpD
      (h p hpC (T.left.basicOpen_le f hpD))

set_option backward.isDefEq.respectTransparency false in
/-- A standard smooth principal open in an affine quotient maps by an open immersion to the
subscheme of the ideal sheaf, and its image contains the points where the denominator is
nonzero on the affine chart. -/
theorem exists_smoothOpenImmersion_of_affine_quotient
    (J : Scheme.IdealSheafData T.left) (hW : IsAffineOpen W) (d : ℕ)
    (c : AffineCoordinateRing ℂ (openOver ℂ T W)) (y : J.subscheme)
    (hy : J.subschemeι y ∈ T.left.basicOpen ((sectionsCoordEquiv W).symm c))
    (hstd : letI : IsAffine (openOver ℂ T W).left := hW
      Algebra.IsStandardSmoothOfRelativeDimension d ℂ
        (Localization.Away (Ideal.Quotient.mk
          ((J.ideal ⟨W, hW⟩).map (sectionsCoordEquiv W).toRingHom) c))) :
    ∃ (V : Scheme) (j : V ⟶ J.subscheme), IsOpenImmersion j ∧ y ∈ range j ∧
      SmoothOfRelativeDimension d (j ≫ J.subschemeι ≫ T.hom) := by
  classical
  let X := openOver ℂ T W
  have : IsAffine X.left := hW
  let A := AffineCoordinateRing ℂ X
  let U : T.left.affineOpens := ⟨W, hW⟩
  let e := sectionsCoordEquiv W
  let K := J.ideal U
  let I := K.map e.toRingHom
  let Q := A ⧸ I
  let r := Ideal.Quotient.mk I c
  let L := Localization.Away r
  let ε : Γ(T.left, W) ⧸ K ≃+* Q := Ideal.quotientEquiv K I e rfl
  let l : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of Q) :=
    Spec.map (CommRingCat.ofHom (algebraMap Q L))
  let v : Spec (CommRingCat.of Q) ⟶ J.glueDataObj U :=
    (Scheme.Spec.mapIso ε.toCommRingCatIso.op).hom
  have : IsIso v := inferInstanceAs (IsIso (Scheme.Spec.mapIso ε.toCommRingCatIso.op).hom)
  have hv : IsOpenImmersion v := IsOpenImmersion.of_isIso v
  have hU : IsOpenImmersion (J.subschemeCover.f U) := J.subschemeCover.map_prop U
  have hl : IsOpenImmersion l :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of Q) r
  let j := l ≫ v ≫ J.subschemeCover.f U
  have hj : IsOpenImmersion j :=
    @IsOpenImmersion.comp _ _ _ l _ hl
      (@IsOpenImmersion.comp _ _ _ v (J.subschemeCover.f U) hv hU)
  have he : e.toCommRingCatIso.hom = W.topIso.inv := by
    change W.ι.appLE W ⊤ W.ι_preimage_self.ge = W.topIso.inv
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have hquot : CommRingCat.ofHom (Ideal.Quotient.mk K) ≫ ε.toCommRingCatIso.hom =
      W.topIso.inv ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) := by
    rw [← he]
    ext b
    exact Ideal.quotientEquiv_mk K I e rfl b
  have hι : v ≫ J.subschemeCover.f U ≫ J.subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ X.left.isoSpec.inv ≫ W.ι := by
    rw [J.subschemeCover_map_subschemeι, J.glueDataObjι_ι]
    change Spec.map ε.toCommRingCatIso.hom ≫ _ = _
    rw [← Spec.map_comp_assoc, hquot, Spec.map_comp, Category.assoc]
    change _ ≫ (Spec.map W.topIso.inv ≫ hW.fromSpec) = _
    have hfrom : hW.fromSpec = Spec.map W.topIso.hom ≫ X.left.isoSpec.inv ≫ W.ι := by
      rw [IsAffineOpen.fromSpec, IsAffineOpen.isoSpec, Iso.trans_inv, Category.assoc]
      rfl
    suffices Spec.map W.topIso.inv ≫ hW.fromSpec = X.left.isoSpec.inv ≫ W.ι by
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ f) this
    erw [hfrom, ← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  have hcomp : j ≫ J.subschemeι ≫ T.hom = Spec.algebraMap ℂ L := by
    rw [show j ≫ J.subschemeι ≫ T.hom =
      l ≫ (v ≫ J.subschemeCover.f U ≫ J.subschemeι) ≫ T.hom by simp only [j, Category.assoc]]
    rw [hι]
    simp only [Category.assoc]
    change l ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫
      (X.left.isoSpec.inv ≫ X.hom) = _
    rw [← affineCoordinateSpecMap ℂ X]
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  refine ⟨_, j, hj, ?_, ?_⟩
  · have hyW : J.subschemeι y ∈ W := T.left.basicOpen_le _ hy
    have hy' : y ∈ (J.subschemeCover.f U).opensRange := by
      rw [J.opensRange_subschemeCover_map U]
      exact hyW
    obtain ⟨p, hp⟩ : y ∈ range (J.subschemeCover.f U) := hy'
    have hp' : hW.fromSpec (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) p) ∈
        T.left.basicOpen (e.symm c) := by
      change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) ≫ hW.fromSpec) p ∈ _
      rw [← J.glueDataObjι_ι U, ← J.subschemeCover_map_subschemeι U, Scheme.Hom.comp_apply]
      exact hp.symm ▸ hy
    have hpD : p ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk K (e.symm c)) := by
      change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) p ∈
        hW.fromSpec ⁻¹ᵁ T.left.basicOpen (e.symm c) at hp'
      rw [hW.fromSpec_preimage_basicOpen] at hp'
      exact hp'
    let p' := inv v p
    have hvp : v p' = p := by simp [p', ← Scheme.Hom.comp_apply]
    have hp'D : p' ∈ PrimeSpectrum.basicOpen r := by
      rw [← hvp] at hpD
      change v p' ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk K (e.symm c)) at hpD
      rw [PrimeSpectrum.mem_basicOpen] at hpD ⊢
      change ε (Ideal.Quotient.mk K (e.symm c)) ∉ p'.asIdeal at hpD
      have hε : ε (Ideal.Quotient.mk K (e.symm c)) = r :=
        (Ideal.quotientEquiv_mk K I e rfl _).trans (congrArg _ (e.apply_symm_apply c))
      exact hε ▸ hpD
    have hp'l : p' ∈ l.opensRange := by
      rw [show l.opensRange = PrimeSpectrum.basicOpen r from
        Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of Q) r]
      exact hp'D
    obtain ⟨z, hz⟩ : p' ∈ range l := hp'l
    refine ⟨z, ?_⟩
    simpa only [j, Scheme.Hom.comp_apply, hz, hvp] using! hp
  · rw [hcomp, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := d)).mpr hstd)

end Langlands.AlgebraicGeometry.PointManifold
