import Langlands.Endoscopy.LieTrace.OrdinaryUnit
import Langlands.Endoscopy.TransferFactor.TorusTransportWeyl
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof

/-! # Removing the inner twist from an ordinary quasi-split image -/

noncomputable section

namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieKernel HarmonicAnalysis MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G G H} {y : Space H} {x : Space G}

namespace OrdinaryContext

/-- A direct admissible image gives a diagram with identity inner comparison. -/
def ImageAt.diagram (Y : C.ImageAt y x) (ht : ∀ g, C.twist g = g) : C.Diagram y x where
  X := Y.Z
  z := x
  target := Y
  b := Iso.refl _
  lift := 1
  inner := by
    intro t
    rw [ht, map_one, inv_one, one_mul, mul_one]
    congr 1
  point := Subtype.ext (Category.comp_id _)

namespace Diagram

variable (d : C.Diagram y x) (ht : ∀ g, C.twist g = g)

include ht in
theorem inverse_inner (t : affinePoints d.target.Z.T.toGrp (CommAlgCat.of F K)) :
    affinePointsTarget _ d.X.i (CommAlgCat.of F K)
      (affinePointsTarget _ (CommGroupScheme.groupHom d.b.inv) (CommAlgCat.of F K) t) =
    (coverPoints F K C.sc d.lift)⁻¹ * affinePointsTarget _ d.target.Z.i (CommAlgCat.of F K) t *
      ((coverPoints F K C.sc d.lift)⁻¹)⁻¹ := by
  have he := d.inner (affinePointsTarget _ (CommGroupScheme.groupHom d.b.inv) (CommAlgCat.of F K) t)
  have ht' : affinePointsTarget _ (CommGroupScheme.groupHom d.b.hom) (CommAlgCat.of F K)
      (affinePointsTarget _ (CommGroupScheme.groupHom d.b.inv) (CommAlgCat.of F K) t) = t :=
    affinePointsTarget_inv_hom d.b.symm t
  rw [ht, ht'] at he
  rw [he]
  group

include ht in
theorem direct_admissible :
    IsAdmissibleEmbedding C.pinS C.pinH C.ell.toAddMonoidHom d.X.i d.target.Y.i
      (d.target.a ≪≫ d.b.symm).hom := by
  obtain ⟨g, e, h, f, hg, hh, hy⟩ := d.target.admissible
  refine ⟨_, _, h, f, isConjugatingIso_trans C.pinS d.target.Z.i d.X.i d.b.symm
    (coverPoints F K C.sc d.lift)⁻¹ (d.inverse_inner ht) hg, hh, fun y₀ => ?_⟩
  rw [Iso.trans_hom, Functor.map_comp, Iso.trans_hom, Functor.mapIso_hom,
    ← Category.assoc f.hom, ← Category.assoc, hy, Category.assoc]

theorem direct_point :
    targetMap (CommGroupScheme.groupHom (d.target.a ≪≫ d.b.symm).hom) F d.target.Y.t = d.X.t := by
  rw [Iso.trans_hom, groupHom_comp_groupHom, targetMap_comp_apply, d.target.point,
    ← d.point, ← targetMap_comp_apply, ← groupHom_comp_groupHom, Iso.symm_hom, Iso.hom_inv_id]
  exact Subtype.ext (Category.comp_id _)

/-- Retain the actual charts of the pair and compose the two torus maps. -/
def direct (ht : ∀ g, C.twist g = g) : C.ImageAt y x where
  Y := d.target.Y
  Z := d.X
  a := d.target.a ≪≫ d.b.symm
  admissible := d.direct_admissible ht
  point := d.direct_point

end Diagram

theorem diagram_iff_imageAt (ht : ∀ g, C.twist g = g) :
    Nonempty (C.Diagram y x) ↔ Nonempty (C.ImageAt y x) :=
  ⟨fun ⟨d⟩ => ⟨d.direct ht⟩, fun ⟨Y⟩ => ⟨Y.diagram ht⟩⟩

end OrdinaryContext

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem OrdinaryGeometry.image_iff [IsSepClosure F K] {D : OrdinaryData G H}
    (h : OrdinaryGeometry C D) (ht : ∀ g, C.twist g = g) :
    D.image y x ↔ Nonempty (C.ImageAt y x) :=
  (h.2.1 y x).trans (OrdinaryContext.diagram_iff_imageAt ht)

/-- Measure correspondence can use the same direct admissible isomorphism
as the image relation. -/
theorem ordinaryMeasuresCorrespond_iff_imageAt (ht : ∀ g, C.twist g = g)
    {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {Q : Kernel H ψ} :
    OrdinaryMeasuresCorrespond C P Q y x ↔
    ∃ (Y : C.ImageAt y x) (e : Cartan H y ≃ₗ[F] Cartan G x), Y.Y.Induces Y.Z Y.a e ∧
      ∃ (hy : Regular H y) (hx : Regular G x) (dV : Measure (Cartan H y)),
        dV.IsAddHaarMeasure ∧ CartanExponential H y dV (Q.measures y hy).dh ∧
        CartanExponential G x (dV.map e) (P.measures x hx).dh := by
  constructor
  · rintro ⟨d, e, he, hm⟩
    exact ⟨d.direct ht, e, he, hm⟩
  · rintro ⟨Y, e, he, hm⟩
    refine ⟨Y.diagram ht, e, ?_, hm⟩
    change Y.Y.Induces Y.Z (Y.a ≪≫ (Iso.refl _).symm) e
    simpa using he

end Langlands.Endoscopy.LieTrace
