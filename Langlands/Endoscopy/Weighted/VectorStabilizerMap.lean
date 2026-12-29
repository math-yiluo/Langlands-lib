import Langlands.Endoscopy.Weighted.CompletedStableOrbit

/-! # The inclusion of the vector stabilizer on coefficient points -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme ActionStabilizer StableOrbit
open scoped CategoryTheory.MonObj RationalLie

universe u
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

namespace VectorSection

/-- Recover a stabilizer isomorphism over the identity with the prescribed
composite into the original group. -/
private theorem descend {S : Scheme.{u}} {G H : GroupScheme S} {Z : Over S}
    (b : SchemeAction G Z) (i : H ⟶ G) (f : S ⟶ S) (e : f = 𝟙 S)
    (x : Over.mk f ⟶ Z) (a : Over.mk (𝟙 S) ⟶ Over.mk f)
    (t : (GroupScheme.baseChange f).obj H ≅ fibreGroup b x)
    (h : t.hom ≫ fibreInclusion b x = (GroupScheme.baseChange f).map i) :
    ∃ u : H ≅ fibreGroup (T := Over.mk (𝟙 S)) b (a ≫ x),
      u.hom ≫ fibreInclusion b (a ≫ x) ≫ (baseChangeIdIso G).hom = i := by
  subst f
  have ha : a = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact (Category.comp_id a.left).symm.trans (Over.w a)
  subst a
  rw [Category.id_comp]
  refine ⟨(baseChangeIdIso H).symm ≪≫ t, ?_⟩
  have hn := ((Functor.mapGrpNatIso Over.pullbackId) ≪≫ Functor.mapGrpIdIso).hom.naturality i
  change (GroupScheme.baseChange (𝟙 S)).map i ≫ (baseChangeIdIso G).hom =
    (baseChangeIdIso H).hom ≫ i at hn
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← Category.assoc t.hom, h, hn,
    Iso.inv_hom_id_assoc]

end VectorSection

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (i : H ⟶ G) (x : RationalLie.Space G)
    (hi : (Lie.elementCentralizer G x.toMul).IsRepresentedBy i)

include hi in
theorem exists_vectorStabilizer :
    ∃ u : H ≅ fibreGroup (Lie.adjointAction G) (vectorSection x),
      u.hom ≫ fibreInclusion (Lie.adjointAction G) (vectorSection x) ≫ (baseChangeIdIso G).hom = i := by
  have hr := hi.baseChange (algebraBaseMap F F)
  rw [← Lie.elementCentralizer_fieldBaseChange (E := F)] at hr
  have hx : Lie.kernelFieldExtension (K := F) G x.toMul =
      (Lie.kernelBaseChangeEquiv F F G F).symm x.toMul := by
    change (Lie.kernelBaseChangeEquiv F F G F).symm (lieKernelMap G (Algebra.ofId F F) x.toMul) = _
    rw [show Algebra.ofId F F = AlgHom.id F F by ext, lieKernelMap_id]
  rw [hx] at hr
  have hf := Lie.elementCentralizer_isRepresentedBy_fibre G (Lie.adjointAction G)
    (Lie.vectorActions G).adjoint_spec F x.toMul
  exact VectorSection.descend (Lie.adjointAction G) i (algebraBaseMap F F) (Spec.map_id _)
    (Lie.vectorPoints G F x) (Over.homMk (𝟙 _) ((Category.id_comp _).trans (Spec.map_id _)))
    (hr.isoOfIsRepresentedBy hf) (hr.isoOfIsRepresentedBy_hom_comp hf)

/-- Stabilizer identification normalized by its inclusion into the ambient group. -/
def vectorStabilizer : H ≅ fibreGroup (Lie.adjointAction G) (vectorSection x) :=
  (exists_vectorStabilizer i x hi).choose

theorem vectorStabilizer_comp :
    (vectorStabilizer i x hi).hom ≫ fibreInclusion (Lie.adjointAction G) (vectorSection x) ≫
      (baseChangeIdIso G).hom = i :=
  (exists_vectorStabilizer i x hi).choose_spec

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem coefficientStabilizer_points {Z : Over (Spec (CommRingCat.of F))}
    [IsSeparated Z.hom] (b : SchemeAction G Z) (p : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ Z)
    (j : H ≅ fibreGroup b p) (hj : j.hom ≫ fibreInclusion b p ≫ (baseChangeIdIso G).hom = i)
    (K : Type u) [Field K] [Algebra F K] (z : Points K H) :
    (coefficientStabilizerEquiv K b p j z).val = z ≫ i.hom.hom := by
  rw [coefficientStabilizerEquiv_val, ← hj, Grp.comp_hom_hom, Grp.comp_hom_hom,
    Grp.comp_hom_hom, Category.assoc, Category.assoc]

end Langlands.Endoscopy.Weighted.GeometricLie
