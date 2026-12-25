import Langlands.Endoscopy.Cover.RationalFactorization
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.CentralIsogeny.QuasiSplitLift
import Langlands.GroupScheme.Rational.NormalSubgroupIntersectionProof
import Langlands.GroupScheme.Rational.SimplyConnectedBorelTorusCocycles
import Langlands.GroupScheme.SimplyConnected.DerivedCoverTorusProductSmoothProof
import Langlands.GroupScheme.SubgroupIntersectionKernelComparison
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # The rational surjectivity step for a Borel pair -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Langlands.AlgebraicGeometry.PointTopology

universe u

namespace RationalFactorization

variable {k : Type u} [Field k] {G D C B : GroupScheme (Spec (CommRingCat.of k))}

/-- Pull back the specified geometric Borel along a central isogeny. -/
theorem borelPreimage (hC : IsConnectedReductive C) (hD : IsConnectedReductive D)
    (π : C ⟶ D) (hπ : IsCentralIsogeny π) (b : B ⟶ D) (hb : IsGeometricBorelSubgroup b) :
    IsGeometricBorelSubgroup (subgroupIntersectionFst π b) := by
  have := hC.isAffineHom
  have hi := isClosedSubgroup_subgroupIntersectionFst π hb.1.isClosedSubgroup
  apply isGeometricBorelSubgroup_of_baseChange_toAlgebraicClosure _ hi
  let β := toAlgebraicClosure k
  let F := GroupScheme.baseChange β
  exact CentralIsogenyBorelPreimage.isBorelSubgroup_of_range_eq_comap
    hC.baseChange_toAlgebraicClosure hD.baseChange_toAlgebraicClosure
    (F.map π) (hπ.baseChange β) (F.map b) hb.2 (F.map _) (hi.baseChange β) (by
      rw [SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.range_baseChangeHom,
        range_subgroupIntersectionFst_eq_comap, SubgroupFunctor.comap_baseChange])

/-- Intersect the Borel with the derived subgroup and pull the intersection back
along the simply connected cover. Its maximal torus has permuted fundamental weights. -/
theorem induced (a : Choice k G) (h : IsAdmissibleChoice k G a) : IsInducedTorus a.scTorus := by
  obtain ⟨B,b,t,hb,ht⟩ := h
  have hG := a.isCover.isConnectedReductive
  have hd := a.isCover.isDerivedSubgroup
  have hD := a.isCover.isSimplyConnectedCover.isSemisimple.isConnectedReductive
  have hsc := a.isCover.isSimplyConnectedCover.isSimplyConnected
  have hC := hsc.isSemisimple.isConnectedReductive
  have := hC.isAffineHom
  have := hC.smooth
  obtain ⟨J,j,hj,he⟩ := (normalSubgroupIntersection k G hG.smooth hG.isAffineHom
    hG.connectedSpace).2 a.derived a.derivedInclusion hd.1 hD.smooth hD.connectedSpace hd.isNormal
      |>.2 B b hb
  let l := subgroupIntersectionFst a.covering j
  have hl : IsGeometricBorelSubgroup l := borelPreimage hC hD a.covering
    a.isCover.isSimplyConnectedCover.isCentralIsogeny j hj
  have : Mono a.derivedInclusion.hom.hom := hd.isRepresentedBy.1
  have : Mono a.scInclusion.hom.hom := a.scInclusion_isMaximalTorus.2.1.mono_overHom
  have : Mono l.hom.hom := hl.1.isClosedSubgroup.mono_overHom
  have hle : SubgroupFunctor.range a.scInclusion ≤ SubgroupFunctor.range l := by
    unfold l
    rw [range_subgroupIntersectionFst_eq_comap a.covering j]
    intro X x hx
    obtain ⟨y,rfl⟩ := (SubgroupFunctor.mem_range (f := a.scInclusion) (T := X) (x := x)).mp hx
    change (y ≫ a.scInclusion.hom.hom) ≫ a.covering.hom.hom ∈ (SubgroupFunctor.range j).carrier X
    apply NormalSubgroupParabolicIntersection.mem_range_of_comp_mem_range_comp
      (h := a.derivedInclusion) j
    rw [he]
    refine ⟨SubgroupFunctor.mem_range.mpr ⟨(y ≫ a.scInclusion.hom.hom) ≫ a.covering.hom.hom,rfl⟩,?_⟩
    have hw := (subgroupIntersection_isPullback (a.covering ≫ a.derivedInclusion) a.inclusion).w
    refine SubgroupFunctor.mem_range.mpr ⟨y ≫ (subgroupIntersectionSnd
      (a.covering ≫ a.derivedInclusion) a.inclusion).hom.hom ≫ t.hom.hom,?_⟩
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ht, ← hw]
    simp only [Grp.comp_hom_hom, Category.assoc, Choice.scInclusion]
  obtain ⟨f,hf⟩ := SubgroupFunctor.exists_factor_of_range_le hle
  exact isInducedTorus_of_borelMaximalTorus hsc l hl f (by rw [hf]; exact a.scInclusion_isMaximalTorus)

section Descent

variable {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {R : CommGroupScheme (Spec (CommRingCat.of k))}
  {U : _root_.CategoryTheory.Over (Spec (CommRingCat.of k))}
  [IsAffineHom U.hom] [Flat U.hom] [Surjective U.hom]

/-- Descend a factorization. Its discrepancy on overlaps belongs to the full
preimage torus, hence it can be killed on this very cover. -/
theorem descend (p : C ⟶ G) (j : T.toGrp ⟶ G) (i : R.toGrp ⟶ C) (d : R.toGrp ⟶ T.toGrp)
    [Mono i.hom.hom] [Mono j.hom.hom]
    (hsq : IsPullback i.hom.hom d.hom.hom p.hom.hom j.hom.hom)
    (hi : IsInducedTorus R) (g : RationalPoint k G.X)
    (r : U ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))) (c : U ⟶ C.X) (t : U ⟶ T.X)
    (he : (c ≫ p.hom.hom) * (t ≫ j.hom.hom) = r ≫ g) :
    ∃ (x : RationalPoint k C.X) (y : RationalPoint k T.X),
      (x ≫ p.hom.hom) * (y ≫ j.hom.hom) = g := by
  have hr : r.left = U.hom := by simpa using r.w
  have hconst {Z : _root_.CategoryTheory.Over (Spec (CommRingCat.of k))} (a b : Z ⟶ U) : a ≫ r = b ≫ r := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left,Over.comp_left,hr,a.w,b.w]
  have hmem {Z : _root_.CategoryTheory.Over (Spec (CommRingCat.of k))} (a b : Z ⟶ U) :
      ∃ z : Z ⟶ R.X, z ≫ i.hom.hom = (Cocycle.coboundary c⁻¹).toFun a b := by
    have hh : ((a ≫ c) ≫ p.hom.hom) * ((a ≫ t) ≫ j.hom.hom) =
        ((b ≫ c) ≫ p.hom.hom) * ((b ≫ t) ≫ j.hom.hom) := by
      rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,
        ← MonObj.comp_mul,← MonObj.comp_mul,he,← Category.assoc,hconst a b,Category.assoc]
    let v := (Cocycle.coboundary c⁻¹).toFun a b
    let w := (a ≫ t) * (b ≫ t)⁻¹
    have hv : v ≫ p.hom.hom = w ≫ j.hom.hom := by
      simp only [v,w,Cocycle.coboundary,GrpObj.comp_inv,inv_inv,MonObj.mul_comp,GrpObj.inv_comp]
      rw [inv_mul_eq_iff_eq_mul,← mul_assoc,hh,mul_inv_cancel_right]
    exact ⟨hsq.lift v w hv, hsq.lift_fst v w hv⟩
  let ξ := (Cocycle.coboundary c⁻¹).lift i hmem
  obtain ⟨f,hf⟩ := ξ.isTrivial_of_isInducedTorus hi
  let c' := c * (f ≫ i.hom.hom)
  let t' := (f ≫ d.hom.hom)⁻¹ * t
  have he' : (c' ≫ p.hom.hom) * (t' ≫ j.hom.hom) = r ≫ g := by
    unfold c' t'
    rw [MonObj.mul_comp,MonObj.mul_comp,GrpObj.inv_comp,Category.assoc,Category.assoc,
      hsq.w,mul_assoc,mul_inv_cancel_left,he]
  have hc {Z : _root_.CategoryTheory.Over (Spec (CommRingCat.of k))} (a b : Z ⟶ U) : a ≫ c' = b ≫ c' := by
    have hv := (Cocycle.coboundary c⁻¹).lift_toFun i hmem a b
    change ξ.toFun a b ≫ i.hom.hom = (a ≫ c⁻¹) * (b ≫ c⁻¹)⁻¹ at hv
    rw [hf,MonObj.mul_comp,GrpObj.inv_comp,GrpObj.comp_inv,GrpObj.comp_inv,inv_inv] at hv
    unfold c'
    rw [MonObj.comp_mul,MonObj.comp_mul,← Category.assoc,← Category.assoc]
    rw [mul_inv_eq_iff_eq_mul] at hv
    rw [hv,← mul_assoc,mul_inv_cancel_left]
  have ht {Z : _root_.CategoryTheory.Over (Spec (CommRingCat.of k))} (a b : Z ⟶ U) : a ≫ t' = b ≫ t' := by
    apply (cancel_mono j.hom.hom).mp
    apply mul_left_cancel (a := (a ≫ c') ≫ p.hom.hom)
    conv_rhs => rw [hc a b]
    rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,
      ← MonObj.comp_mul,← MonObj.comp_mul,he',← Category.assoc,hconst a b,Category.assoc]
  obtain ⟨x,hx,hx'⟩ := exists_section_of_forall_eq c' hc
  obtain ⟨y,hy,hy'⟩ := exists_section_of_forall_eq t' ht
  let x' : RationalPoint k C.X := Over.homMk x hx'
  let y' : RationalPoint k T.X := Over.homMk y hy'
  have hs : r ≫ x' = c' := Over.OverMorphism.ext (by rw [Over.comp_left,hr]; exact hx)
  have hu : r ≫ y' = t' := Over.OverMorphism.ext (by rw [Over.comp_left,hr]; exact hy)
  have : Epi r.left := hr.symm ▸ (inferInstance : Epi U.hom)
  have : Epi r := Over.epi_of_epi_left r
  refine ⟨x',y',(cancel_epi r).mp ?_⟩
  rw [MonObj.comp_mul,← Category.assoc,← Category.assoc,hs,hu,he']

end Descent

/-- Pull multiplication back along the point to obtain the cover on which to descend. -/
theorem factor {T R : CommGroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom C.X.hom] [IsAffineHom T.X.hom] [IsAffineHom G.X.hom]
    (p : C ⟶ G) (j : T.toGrp ⟶ G) (i : R.toGrp ⟶ C) (d : R.toGrp ⟶ T.toGrp)
    [Mono i.hom.hom] [Mono j.hom.hom]
    (hsq : IsPullback i.hom.hom d.hom.hom p.hom.hom j.hom.hom)
    (hi : IsInducedTorus R) (hs : Smooth (subgroupProductMap p j).left)
    (hv : Surjective (subgroupProductMap p j).left) (g : RationalPoint k G.X) :
    ∃ (x : RationalPoint k C.X) (y : RationalPoint k T.X),
      (x ≫ p.hom.hom) * (y ≫ j.hom.hom) = g := by
  let m := subgroupProductMap p j
  have hA : IsAffineHom (C.X ⊗ T.X).hom := by
    change IsAffineHom (pullback.fst C.X.hom T.X.hom ≫ C.X.hom)
    let : IsAffineHom (pullback.fst C.X.hom T.X.hom) :=
      MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom T.X.hom)
    infer_instance
  have : IsAffine (C.X ⊗ T.X).left := isAffine_of_isAffineHom (C.X ⊗ T.X).hom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffineHom m.left := isAffineHom_of_isAffine _
  have : Smooth m.left := hs
  have : Surjective m.left := hv
  let U := Over.mk (pullback.snd m.left g.left)
  have : IsAffineHom U.hom := MorphismProperty.pullback_snd _ _ (inferInstance : IsAffineHom m.left)
  have : Flat U.hom := inferInstanceAs (Flat (pullback.snd m.left g.left))
  have : Surjective U.hom := inferInstanceAs (Surjective (pullback.snd m.left g.left))
  let r : U ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk U.hom (Category.comp_id _)
  let z : U ⟶ C.X ⊗ T.X := Over.homMk (pullback.fst m.left g.left) (by
    change pullback.fst m.left g.left ≫ (C.X ⊗ T.X).hom = pullback.snd m.left g.left
    rw [← m.w,pullback.condition_assoc,g.w]
    exact Category.comp_id _)
  have hz : z ≫ m = r ≫ g := Over.OverMorphism.ext (pullback.condition (f := m.left) (g := g.left))
  apply descend p j i d hsq hi g r (z ≫ fst C.X T.X) (z ≫ snd C.X T.X)
  rw [Category.assoc,Category.assoc,← MonObj.comp_mul]
  exact hz

end RationalFactorization

/-- The product of rational points surjects for every admissible Borel pair. -/
theorem rationalFactorization : RationalFactorizationStatement.{u} := by
  intro k _ G a h
  have hi := RationalFactorization.induced a h
  refine ⟨hi,?_⟩
  intro g
  have := a.isCover.isConnectedReductive.isAffineHom
  have := a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  have : IsAffineHom a.torus.X.hom := a.isMaximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : Mono a.inclusion.hom.hom := a.isMaximal.2.1.mono_overHom
  have : Mono a.scInclusion.hom.hom := a.scInclusion_isMaximalTorus.2.1.mono_overHom
  have hs := derivedCoverTorusProductSmooth k G a.derived a.cover a.torus
    a.derivedInclusion a.covering a.inclusion a.isCover a.isMaximal
  have hv := surjective_subgroupProductMap_of_surjective_first a.covering a.derivedInclusion
    a.inclusion a.isCover.isSimplyConnectedCover.isCentralIsogeny.surjective
    (derivedMaximalTorusProductSurjectivity k G a.derived a.torus a.derivedInclusion a.inclusion
      a.isCover.isConnectedReductive a.isCover.isDerivedSubgroup a.isMaximal)
  let e := ringTestSelfIso k
  obtain ⟨x,y,he⟩ := RationalFactorization.factor (T := a.torus) (R := a.scTorus)
    (a.covering ≫ a.derivedInclusion) a.inclusion a.scInclusion (CommGroupScheme.groupHom a.scToTorus)
    (subgroupIntersection_isPullback _ _) hi hs hv (e.inv ≫ g)
  refine ⟨e.hom ≫ x,e.hom ≫ y,?_⟩
  change ((e.hom ≫ x) ≫ (a.covering ≫ a.derivedInclusion).hom.hom) *
    ((e.hom ≫ y) ≫ a.inclusion.hom.hom) = g
  rw [Category.assoc,Category.assoc,← MonObj.comp_mul,he,e.hom_inv_id_assoc]

end Langlands.Endoscopy.Cover
