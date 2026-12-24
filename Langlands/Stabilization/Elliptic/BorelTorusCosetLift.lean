import Langlands.Stabilization.Elliptic.StableClassRationalSteps
import Langlands.Stabilization.Elliptic.RegularTransferUnique
import Langlands.Stabilization.Elliptic.FirstObstructionDescent
import Langlands.GroupScheme.Rational.NormalSubgroupIntersectionProof
import Langlands.GroupScheme.Rational.SimplyConnectedBorelTorusCocycles
import Langlands.GroupScheme.Reductive.TitsKernelTorus
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.GroupScheme.Derived.MaximalTorusProductSurjectivityProof
import Langlands.GroupScheme.Derived.CocenterTorusQuotientData
import Langlands.GroupScheme.SubgroupIntersectionKernelComparison
import Langlands.GroupScheme.DominantHomFaithfullyFlat
import Langlands.GroupScheme.Torus.InducedQuotientPointSurjectivityProof
import Langlands.GroupScheme.Rational.TorusSplitPart
import Langlands.GroupScheme.AlgebraicGaloisPointDescent
import Langlands.GroupScheme.IntegralModel
import Langlands.GroupScheme.Rational.RootConeIntersectionDescent
import Langlands.GroupScheme.Reductive.StarActionQuasiSplitProof
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Lifting a Galois-stable class to a coset of the derived group -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Torus

variable {F : Type} [Field F]

/-- In a connected reductive group whose derived subgroup is simply connected, the
intersection of the derived subgroup with a maximal torus contained in a geometric Borel
subgroup is an induced torus. -/
theorem isInducedTorus_derivedIntersection
    {G D B : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (d : D ⟶ G) (hd : IsDerivedSubgroup d) [Mono d.hom.hom]
    (hsc : IsSimplyConnected D) (i : B ⟶ G) (hi : IsGeometricBorelSubgroup i)
    (f : T.toGrp ⟶ B) (j : T.toGrp ⟶ G) (hf : f ≫ i = j) (hj : IsMaximalTorus j) :
    IsInducedTorus (commutativeSubgroupIntersection j d) := by
  have hD := hsc.isSemisimple.isConnectedReductive
  let : Smooth D.X.hom := hD.smooth
  let : IsAffineHom D.X.hom := hD.isAffineHom
  let : LocallyOfFiniteType D.X.hom := inferInstance
  obtain ⟨-, hB⟩ := normalSubgroupIntersection F G hG.smooth hG.isAffineHom hG.connectedSpace
  obtain ⟨-, hBD⟩ := hB D d hd.1 hD.smooth hD.connectedSpace hd.isNormal
  obtain ⟨BD, iD, hiD, hrange⟩ := hBD B i hi
  have hmax := isMaximalTorus_commutativeSubgroupIntersectionSnd_derived hG d hd j hj
  have hcl : IsClosedImmersion (iD ≫ d).hom.hom.left := by
    have : IsClosedImmersion iD.hom.hom.left := hiD.1.isClosedSubgroup
    have : IsClosedImmersion d.hom.hom.left := hd.1
    change IsClosedImmersion (iD.hom.hom.left ≫ d.hom.hom.left)
    infer_instance
  have : Mono (iD ≫ d).hom.hom := Over.mono_of_mono_left _
  have hrep : (SubgroupFunctor.range (iD ≫ d)).IsRepresentedBy (iD ≫ d) := ⟨inferInstance, rfl⟩
  have hle : SubgroupFunctor.range (commutativeSubgroupIntersectionSnd j d ≫ d) ≤
      SubgroupFunctor.range (iD ≫ d) := by
    have hji : SubgroupFunctor.range j ≤ SubgroupFunctor.range i := by
      rw [← hf]
      intro U x hx
      obtain ⟨y, hy⟩ := hx
      refine ⟨y ≫ f.hom.hom, ?_⟩
      change (y ≫ f.hom.hom) ≫ i.hom.hom = x
      rw [Category.assoc, ← Grp.comp_hom_hom]
      exact hy
    rw [hrange, ← commutativeSubgroupIntersection_condition, range_commutativeSubgroupIntersection]
    intro U x hx
    change x ∈ (SubgroupFunctor.range j).carrier U ⊓ (SubgroupFunctor.range d).carrier U at hx
    change x ∈ (SubgroupFunctor.range d).carrier U ⊓ (SubgroupFunctor.range i).carrier U
    exact Subgroup.mem_inf.mpr ⟨(Subgroup.mem_inf.mp hx).2, hji U (Subgroup.mem_inf.mp hx).1⟩
  let t0 := hrep.factorHom (commutativeSubgroupIntersectionSnd j d ≫ d) hle
  have ht0 : t0 ≫ iD = commutativeSubgroupIntersectionSnd j d := by
    apply hd.isRepresentedBy.hom_ext
    rw [Category.assoc]
    exact hrep.factorHom_comp _ _
  exact isInducedTorus_of_borelMaximalTorus hsc iD hiD t0 (ht0 ▸ hmax)

/-- The restriction to a maximal torus of the fppf quotient of a connected reductive group by
its derived subgroup is the fppf quotient by the intersection of the torus with the derived
subgroup. -/
theorem isFppfQuotient_torus_cocenter
    {G D : GroupScheme (Spec (CommRingCat.of F))}
    {T Q : CommGroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (d : D ⟶ G) (hd : IsDerivedSubgroup d) [Mono d.hom.hom]
    (j : T.toGrp ⟶ G) (hj : IsMaximalTorus j) (q : G ⟶ Q.toGrp) (hQ : IsTorus Q.toGrp)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q) :
    RelativeRoot.IsFppfQuotient
      (SubgroupFunctor.range (commutativeSubgroupIntersectionFst j d)) (j ≫ q) := by
  let : IsAffineHom Q.X.hom := (GroupScheme.IsTorus.isConnectedReductive_of_fieldSplitting hQ).isAffineHom
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  have hsurj : Surjective (j ≫ q).hom.hom.left :=
    hd.surjective_comp_of_surjective_product j q
      (derivedMaximalTorusProductSurjectivity F G D T d j hG hd hj) hq.2.1
  let : Surjective (j ≫ q).hom.hom.left := hsurj
  let : IsAffineHom T.X.hom := (GroupScheme.IsTorus.isConnectedReductive_of_fieldSplitting hj.1).isAffineHom
  let : Smooth T.X.hom := hj.1.smooth
  let : Smooth Q.X.hom := hQ.smooth
  let : IsReduced Q.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      F Q.X.left Q.X.hom
  let : IsDominant (j ≫ q).hom.hom.left := inferInstance
  let : IsSchemeTheoreticallyDominant (j ≫ q).hom.hom.left :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  have hflat := (DominantHom.flat_surjective (j ≫ q)).1
  have hlft : LocallyOfFiniteType (j ≫ q).hom.hom.left := by
    have : LocallyOfFiniteType ((j ≫ q).hom.hom.left ≫ Q.X.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp _ Q.X.hom
  let : IsLocallyNoetherian Q.X.left := LocallyOfFiniteType.isLocallyNoetherian Q.X.hom
  refine ⟨hflat, hsurj, inferInstance, ?_⟩
  rw [range_kernelι_comp_eq_comap, hq.2.2.2, range_subgroupIntersectionFst_eq_comap]

/-- Rational points of the maximal torus of a field-defined Borel pair surject onto the
rational points of the cocenter, when the derived subgroup is simply connected. -/
theorem torus_cocenter_points_surjective
    {G D B : GroupScheme (Spec (CommRingCat.of F))}
    {T Q : CommGroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (d : D ⟶ G) (hd : IsDerivedSubgroup d) [Mono d.hom.hom]
    (hsc : IsSimplyConnected D) (i : B ⟶ G) (hi : IsGeometricBorelSubgroup i)
    (f : T.toGrp ⟶ B) (j : T.toGrp ⟶ G) (hf : f ≫ i = j) (hj : IsMaximalTorus j)
    (q : G ⟶ Q.toGrp) (hQ : IsTorus Q.toGrp)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q) :
    Function.Surjective (GroupScheme.affinePointsTarget T.toGrp (j ≫ q) (CommAlgCat.of F F)) :=
  inducedTorusQuotientPointSurjectivity F F (commutativeSubgroupIntersection j d) T.toGrp
    Q.toGrp (commutativeSubgroupIntersectionFst j d) (j ≫ q)
    (isInducedTorus_derivedIntersection hG d hd hsc i hi f j hf hj)
    (isClosedSubgroup_commutativeSubgroupIntersectionFst j d hd.1)
    (isCentral_to_commGroupScheme _)
    (GroupScheme.IsTorus.isConnectedReductive_of_fieldSplitting hj.1) (GroupScheme.IsTorus.isConnectedReductive_of_fieldSplitting hQ)
    (isFppfQuotient_torus_cocenter hG d hd j hj q hQ hq)

end Torus

section Points

variable {F : Type} [Field F] [NumberField F]

local notation "K" => AlgebraicClosure F

omit [NumberField F] in
/-- The image in a commutative quotient of a point whose geometric class is Galois stable is
fixed by the Galois group. -/
theorem affinePointsTarget_mem_fixedSubgroup {G : GroupScheme (Spec (CommRingCat.of F))}
    {Q : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine Q.X.left] (q : G ⟶ Q.toGrp)
    (w : G.affinePoints (CommAlgCat.of F K)) (hw : IsGaloisStableClass w) :
    G.affinePointsTarget q (CommAlgCat.of F K) w ∈ GaloisPoint.fixedSubgroup F K Q.toGrp := by
  intro σ
  obtain ⟨c, hc⟩ := isConj_iff.mp (hw σ)
  have hnat := congrArg (fun φ => φ w) (G.affinePointsTarget_naturality q
    (CommAlgCat.ofHom (σ : K →ₐ[F] K)))
  simp only [MonoidHom.comp_apply] at hnat
  have hcq := congrArg (G.affinePointsTarget q (CommAlgCat.of F K)) hc
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at hcq
  change GroupScheme.affinePointMap Q.toGrp (CommAlgCat.ofHom (σ : K →ₐ[F] K))
    (G.affinePointsTarget q (CommAlgCat.of F K) w) = _
  rw [hnat]
  exact hcq

/-- A point over the algebraic closure whose geometric class is Galois stable is the product of
a rational point of a torus and a point of a subgroup, when the subgroup is the kernel of a
homomorphism to a commutative affine group and the rational points of the torus surject onto
the rational points of that group. -/
theorem exists_torus_mul_kernel
    {G D : GroupScheme (Spec (CommRingCat.of F))}
    {T Q : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine Q.X.left]
    (d : D ⟶ G) (j : T.toGrp ⟶ G) (q : G ⟶ Q.toGrp)
    (hq : SubgroupFunctor.range (kernelι q) = SubgroupFunctor.range d)
    (hsurj : Function.Surjective (GroupScheme.affinePointsTarget T.toGrp (j ≫ q) (CommAlgCat.of F F)))
    (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hy : IsGaloisStableClass (baseChangeBasePointsEquiv (algebraBaseMap F K) G y)) :
    ∃ (t : rationalPoints T.toGrp)
      (x : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj D)),
      y = baseChangeSectionHom (algebraBaseMap F K) G (rationalPoints.map j t) *
        rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F K)).map d) x := by
  obtain ⟨s0, hs0⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F K Q.toGrp _).mpr
    (affinePointsTarget_mem_fixedSubgroup q _ hy)
  obtain ⟨t0, ht0⟩ := hsurj s0
  obtain ⟨t, ht⟩ := exists_extendSection_eq_affineMap F T.toGrp K t0
  let u := baseChangeSectionHom (algebraBaseMap F K) G (rationalPoints.map j t)
  have hu : baseChangeBasePointsEquiv (algebraBaseMap F K) G u =
      extendSection F G K (t ≫ j.hom.hom) :=
    baseChangeBasePointsEquiv_baseChangeSectionHom _
  have huq : G.affinePointsTarget q (CommAlgCat.of F K)
        (baseChangeBasePointsEquiv (algebraBaseMap F K) G u) =
      G.affinePointsTarget q (CommAlgCat.of F K)
        (baseChangeBasePointsEquiv (algebraBaseMap F K) G y) := by
    rw [hu, ← hs0, ← ht0]
    have ht' := congrArg (fun z => z ≫ (j ≫ q).hom.hom) ht
    simp only [extendSection, MonoidHom.coe_mk, OneHom.coe_mk, Lie.affineMap_apply,
      Category.assoc, Grp.comp_hom_hom] at ht'
    simp only [extendSection, MonoidHom.coe_mk, OneHom.coe_mk,
      GroupScheme.affinePointsTarget_apply, GaloisPoint.extend,
      GroupScheme.affinePointMap_apply, Category.assoc, Grp.comp_hom_hom]
    exact ht'
  have hv : baseChangeBasePointsEquiv (algebraBaseMap F K) G (u⁻¹ * y) ∈
      (SubgroupFunctor.range d).carrier (Over.mk (algebraBaseMap F K)) := by
    rw [← hq, mem_range_kernelι_iff]
    change G.affinePointsTarget q (CommAlgCat.of F K)
      (baseChangeBasePointsEquiv (algebraBaseMap F K) G (u⁻¹ * y)) = 1
    rw [map_mul, map_inv, map_mul, map_inv, huq, inv_mul_cancel]
  obtain ⟨x, hx⟩ := SubgroupFunctor.mem_range.mp
    ((baseChangeBasePointsEquiv_mem_range (algebraBaseMap F K) d (u⁻¹ * y)).mpr hv)
  refine ⟨t, x, ?_⟩
  change y = u * (x ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map d).hom.hom)
  rw [hx, mul_inv_cancel_left]

end Points

/-- Kottwitz (1982), proof of Theorem 4.1: the lift of a Galois-stable class to a coset of
the derived group through a rational point of the torus of a field-defined Borel pair. -/
theorem borelTorusCosetLift : BorelTorusCosetLiftStatement := by
  intro F _ _ G hG hsc a y hy
  have hred := hG.isConnectedReductive
  have hd : IsDerivedSubgroup a.derivedInclusion := a.isCover.isDerivedSubgroup
  have : Mono a.derivedInclusion.hom.hom := hd.isRepresentedBy.1
  obtain ⟨B, i, hi⟩ := hG.exists_isGeometricBorelSubgroup
  obtain ⟨T, f, hf⟩ := StarActionQuasiSplit.exists_isMaximalTorus_comp_of_isGeometricBorel hred hi
  obtain ⟨Q, q, hQa, hq, hQ, -⟩ :=
    cocenterQuotientExistence F G a.derived a.derivedInclusion hred hd
  have hsurj := torus_cocenter_points_surjective hred a.derivedInclusion hd (hsc a) i hi f
    (f ≫ i) rfl hf q hQ hq
  refine ⟨B, i, T, f ≫ i, hi, ⟨hi.1, hf, f, rfl⟩, ?_⟩
  exact exists_torus_mul_kernel a.derivedInclusion (f ≫ i) q hq.2.2.2 hsurj y hy

end Langlands.Stabilization.Elliptic
