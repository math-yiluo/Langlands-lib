import Langlands.Endoscopy.Weighted.LieSectionIntegral
import Langlands.GroupScheme.Lie.VectorActionProof
import Langlands.GroupScheme.StabilizerTransportProof
import Langlands.GroupScheme.RepresentedSubgroup

/-! # The stabilizer of a relative Lie section represents the element centralizer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

open Langlands.Ngo
namespace Langlands.Endoscopy.Weighted.LieSection
open scoped RationalLie Langlands.GroupScheme.Lie.FieldLie
universe u

private def projection {S : Scheme.{u}} (U : Over S) : U ⟶ Over.mk (𝟙 S) :=
  Over.homMk U.hom (Category.comp_id _)

private theorem fibre_iff {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S}
    (b : SchemeAction G Z) (z : Over.mk (𝟙 S) ⟶ Z) (U : Over S) (g : U ⟶ G.X) :
    g ∈ (SubgroupFunctor.range (fibreInclusion b z ≫ (baseChangeIdIso G).hom)).carrier U ↔
      b.act g (projection U ≫ z) = projection U ≫ z := by
  let T := Over.mk (𝟙 S)
  let e := baseChangeIdIso G
  let j : U ≅ (Over.map (𝟙 S)).obj U :=
    Over.isoMk (Iso.refl _) (by simp)
  let h := g ≫ e.inv.hom.hom
  have hg : h ≫ e.hom.hom.hom = g := by
    dsimp only [h]
    rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  have hr : g ∈ (SubgroupFunctor.range (fibreInclusion b z ≫ e.hom)).carrier U ↔
      h ∈ (SubgroupFunctor.range (fibreInclusion b z)).carrier U := by
    conv => lhs; rw [← hg]
    rw [SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
    simp only [Grp.comp_hom_hom, ← Category.assoc, cancel_mono]
  have hj : j.hom ≫ basePoint (Z := T) U = projection U := by
    apply Over.OverMorphism.ext
    exact Category.id_comp _
  have he : j.hom ≫ baseChangePointsEquiv T.hom G U h = g := by
    refine Eq.trans ?_ hg
    apply Over.OverMorphism.ext
    change _ = (h ≫ (baseChangeIdIso G).hom.hom.hom).left
    conv => rhs; rw [Over.comp_left, baseChangeIdIso_hom_left]
    exact Category.id_comp _
  rw [hr, mem_range_fibreInclusion_iff, ← cancel_epi j.hom, b.naturality, he,
    ← Category.assoc _ (basePoint (Z := T) U) z, hj]

section
variable {k : Type u} [Field k] {G : GroupScheme (Spec (.of k))} [IsAffineHom G.X.hom]
  (V : RelativeVector G) (A : Type u) [CommRing A] [Algebra k A]

private theorem affine_chart (x : RationalLie.Space G) :
    projection ((algSpec (.of k)).obj (op (CommAlgCat.of k A))) ≫ lieSectionEquiv V x =
      vectorPoints G A (lieKernelMapLinear G (Algebra.ofId k A) x) ≫
        ((relativeVectorAffine.2 G).2 V).choose.hom := by
  let e := ((relativeVectorAffine.2 G).2 V).choose
  have h : (ringTestSelfIso k).hom ≫ lieSectionEquiv V x = vectorPoints G k x ≫ e.hom := by
    have h' := (rationalPointEquiv k V.X).apply_symm_apply
      ((Iso.homCongr (Iso.refl _) e) (vectorPoints G k x))
    change ((ringTestSelfIso k).hom ≫ lieSectionEquiv V x) ≫ 𝟙 _ =
      (𝟙 _ ≫ vectorPoints G k x) ≫ e.hom at h'
    rwa [Category.comp_id, Category.id_comp] at h'
  let f := (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Algebra.ofId k A)).op
  have hp : projection ((algSpec (.of k)).obj (op (CommAlgCat.of k A))) =
      f ≫ (ringTestSelfIso k).hom := by
    apply Over.OverMorphism.ext
    exact (Category.comp_id (Spec.algebraMap k A)).symm
  change _ = vectorPoints G A (Additive.ofMul (lieKernelMap G (Algebra.ofId k A) x.toMul)) ≫ e.hom
  rw [hp, Category.assoc, h, vectorPoints_naturality, Category.assoc]

private theorem affine_iff (x : RationalLie.Space G) (g : G.affinePoints (CommAlgCat.of k A)) :
    V.adjointAction.act g (projection _ ≫ lieSectionEquiv V x) = projection _ ≫ lieSectionEquiv V x ↔
      g ∈ (elementCentralizer G x.toMul).carrier ((algSpec (.of k)).obj (op (CommAlgCat.of k A))) := by
  rw [affine_chart, ← ((relativeVectorAffine.2 G).2 V).choose_spec.2.2 _
    (vectorActions G).adjoint_spec, (vectorActions G).adjoint_spec, cancel_mono,
    (vectorPoints G A).injective.eq_iff, mem_elementCentralizer_adjoint_iff]
  rfl

private theorem affine_ext (U : Over (Spec (.of k))) {Z : Scheme.{u}} {f g : U.left ⟶ Z}
    (h : ∀ (B : Type u) [CommRing B] [Algebra k B]
      (a : (algSpec (.of k)).obj (op (CommAlgCat.of k B)) ⟶ U), a.left ≫ f = a.left ≫ g) :
    f = g := by
  refine Scheme.Cover.hom_ext U.left.affineOpenCover.openCover _ _ fun j => ?_
  let : Algebra k (U.left.affineOpenCover.X j) :=
    (Spec.preimage (U.left.affineOpenCover.f j ≫ U.hom)).hom.toAlgebra
  let a : (algSpec (.of k)).obj (op (CommAlgCat.of k (U.left.affineOpenCover.X j))) ⟶ U :=
    Over.homMk (U.left.affineOpenCover.f j) (Spec.map_preimage _).symm
  exact h _ a

private theorem projection_comp {S : Scheme.{u}} {U W Z : Over S}
    (a : W ⟶ U) (z : Over.mk (𝟙 S) ⟶ Z) : a ≫ projection U ≫ z = projection W ≫ z := by
  rw [← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  exact a.w

/-- The image of the fibre inclusion is the centralizer on every test scheme. -/
theorem fibre_range_eq (x : RationalLie.Space G) :
    SubgroupFunctor.range (fibreInclusion V.adjointAction (lieSectionEquiv V x) ≫
      (baseChangeIdIso G).hom) = elementCentralizer G x.toMul := by
  refine SubgroupFunctor.ext fun U => Subgroup.ext fun g => ?_
  rw [fibre_iff]
  constructor
  · intro hg B _ _ a
    have ha := congrArg (fun z => a ≫ z) hg
    dsimp only at ha
    rw [SchemeAction.naturality, projection_comp] at ha
    have hm := (affine_iff V B x (a ≫ g)).mp ha
    simpa only [Category.id_comp] using hm B (𝟙 _)
  · intro hg
    apply Over.OverMorphism.ext
    apply affine_ext U
    intro B _ _ a
    change (a ≫ V.adjointAction.act g (projection U ≫ lieSectionEquiv V x)).left =
      (a ≫ projection U ≫ lieSectionEquiv V x).left
    rw [SchemeAction.naturality, projection_comp]
    exact congrArg CommaMorphism.left ((affine_iff V B x (a ≫ g)).mpr
      ((elementCentralizer G x.toMul).comp_mem a hg))

attribute [local instance] RelativeVector.affine

/-- Identify a representative of the Lie-element centralizer with the stabilizer fibre. -/
def fibreIso (x : RationalLie.Space G) {H : GroupScheme (Spec (.of k))} (i : H ⟶ G)
    (hi : (elementCentralizer G x.toMul).IsRepresentedBy i) :
    H ≅ fibreGroup V.adjointAction (lieSectionEquiv V x) :=
  hi.isoOfIsRepresentedBy (i₂ := fibreInclusion V.adjointAction (lieSectionEquiv V x) ≫
    (baseChangeIdIso G).hom)
    ⟨((isClosedSubgroup_fibreInclusion V.adjointAction (lieSectionEquiv V x)).comp_iso
      (baseChangeIdIso G)).mono_overHom, fibre_range_eq V x⟩

end
end Langlands.Endoscopy.Weighted.LieSection
