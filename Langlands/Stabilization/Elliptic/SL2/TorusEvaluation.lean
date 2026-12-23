import Langlands.Stabilization.Elliptic.SL2.Specialization
import Langlands.Stabilization.Elliptic.TorusOrbital
import Langlands.Stabilization.Elliptic.FirstObstructionVanishing

/-! # Stable orbital integrals on the elliptic endoscopic tori of SL₂ -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Global GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.EllipticSL2
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Points of a group scheme isomorphic to a commutative group scheme commute. -/
theorem points_comm_of_iso {F : Type} [Field F] {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {H : GroupScheme (Spec (CommRingCat.of F))} (κ : S.toGrp ≅ H)
    (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ H.X) : x * y = y * x := by
  have hback (w : T ⟶ H.X) : (w ≫ κ.inv.hom.hom) ≫ κ.hom.hom.hom = w := by
    rw [Category.assoc]
    change w ≫ (κ.inv ≫ κ.hom).hom.hom = w
    rw [κ.inv_hom_id]
    exact Category.comp_id w
  calc x * y = ((x ≫ κ.inv.hom.hom) ≫ κ.hom.hom.hom) * ((y ≫ κ.inv.hom.hom) ≫ κ.hom.hom.hom) := by
        rw [hback, hback]
    _ = ((x ≫ κ.inv.hom.hom) * (y ≫ κ.inv.hom.hom)) ≫ κ.hom.hom.hom := (MonObj.mul_comp _ _ _).symm
    _ = ((y ≫ κ.inv.hom.hom) * (x ≫ κ.inv.hom.hom)) ≫ κ.hom.hom.hom := by
        rw [mul_comm (x ≫ κ.inv.hom.hom)]
    _ = y * x := by rw [MonObj.mul_comp, hback, hback]

/-- Rational points with the same image over the algebraic closure have the same adelic
image. -/
theorem extendSection_adeles_eq {F : Type} [Field F] [NumberField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] (a b : SectionPoints F H)
    (h : extendSection F H (AlgebraicClosure F) a = extendSection F H (AlgebraicClosure F) b) :
    extendSection F H (Adeles F) a = extendSection F H (Adeles F) b := by
  apply CocharacterDatum.affineMap_injective (G := H)
    (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F)
    (Algebra.TensorProduct.includeLeft_injective (algebraMap F (AlgebraicClosure F)).injective)
  rw [RegularDatum.affineMap_extendSection, RegularDatum.affineMap_extendSection,
    ← RegularDatum.affineMap_extendSection H
      (Algebra.TensorProduct.includeRight : AlgebraicClosure F →ₐ[F] GeometricAdeles F) a,
    ← RegularDatum.affineMap_extendSection H
      (Algebra.TensorProduct.includeRight : AlgebraicClosure F →ₐ[F] GeometricAdeles F) b, h]

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}
  {I : TraceIndex p} {e : EllipticTrace F ≃ StrongClass F (group F)}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)} {M : DualModel F (group F) L}
  {R : TripleSection F L}

namespace TransferIndex

variable (B : TransferIndex I e M R) (T : R.Tests)

/-- The rational point of the endoscopic group `H_E` corresponding to a point `z` of the
norm-one torus `T_d(F)`: the image of `z` under the identification `(B.torus E).iso` of the
norm-one torus with `H_E`. -/
noncomputable def torusPoint (E : Quadratics F) (z : RegularPoints (p E).d) :
    SectionPoints F (B.index (some E)).val.H :=
  rationalPoints.map (B.torus E).iso.hom ((rationalTorusEquiv (p E).d).symm z.val)

/-- The representative of the endoscopic class of a regular torus point is the image of the
point. -/
theorem rep_element_eq (E : Quadratics F) (z : RegularPoints (p E).d)
    [IsAffine (B.index (some E)).val.H.X.left] :
    extendSection F (B.index (some E)).val.H (Adeles F) ((B.torus E).classes z).val.rep.element =
      extendSection F (B.index (some E)).val.H (Adeles F) (B.torusPoint E z) := by
  apply extendSection_adeles_eq
  have hc := points_comm_of_iso (B.torus E).iso
  have h := (B.torus E).point z
  have hw := ((B.torus E).classes z).val.property.choose_spec
  change StrongRepresentative.stable ((B.torus E).classes z).val.rep = _ at hw
  change ((B.torus E).classes z).val.val = _ at h
  rw [← hw] at h
  exact (TorusOrbital.mk_eq_mk_iff hc _ _).mp h

/-- The transferred function at the representative is the pulled-back function on the norm-one
torus at the point. -/
theorem f_rep_eq (E : Quadratics F) (z : RegularPoints (p E).d) :
    (T (B.index (some E))).f (extendSection F (B.index (some E)).val.H (Adeles F)
      ((B.torus E).classes z).val.rep.element) = torusValue (B.torusTests T) E z := by
  have := (T (B.index (some E))).measures.affine
  rw [rep_element_eq]
  rfl

/-- The stable orbital integral of the transferred function at the class of a regular point of
the norm-one torus, before evaluating the dual torus invariant. -/
theorem stableOrbital_torus_eq (E : Quadratics F) (z : RegularPoints (p E).d) :
    let u := T (B.index (some E))
    u.measures.stableOrbital u.f ((B.torus E).classes z).val =
      B.mass T E * torusValue (B.torusTests T) E z /
        (Coefficient.tauOne (Elliptic.torusAction ((B.torus E).classes z).val.rep.a)
          (Elliptic.torusAction_open ((B.torus E).classes z).val.rep.a) : ℂ) := by
  intro u
  rw [TorusOrbital.stableOrbital_eq (points_comm_of_iso (B.torus E).iso), f_rep_eq]
  rfl

end TransferIndex

end Langlands.Stabilization.Elliptic.SL2
