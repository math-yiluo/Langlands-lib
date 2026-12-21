import Langlands.Endoscopy.Weighted.ScalarCentralizer
import Langlands.Endoscopy.Weighted.ScalarTorusTransport
import Langlands.Endoscopy.Weighted.GeometricWeightProof
import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.GroupScheme.Lie.RootOrbitCharacterAction

/-! # Scalar restriction of rational class invariants -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme RationalLie StableOrbit LocalDuality
open GeometricLie GroupScheme.TorusPointsTensorGalois
open scoped CategoryTheory.MonObj RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {F E K L : Type u} [Field F] [Field E] [Field K] [Field L]
    [Algebra F E] [Algebra F K] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    {M : GroupScheme (Spec (CommRingCat.of F))}
    {N : GroupScheme (Spec (CommRingCat.of E))}

local notation "bc" => GroupScheme.baseChange (algebraBaseMap F E)
local notation "ME" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F E)) M

namespace ScalarPoints
variable (j : K ≃ₐ[F] L) (i : (GroupScheme.baseChange (algebraBaseMap F E)).obj M ⟶ N)

/-- Transport of geometric points respects a square of homomorphisms over the extension. -/
theorem target {A : GroupScheme (Spec (CommRingCat.of F))}
    {B : GroupScheme (Spec (CommRingCat.of E))} (t : (bc).obj A ⟶ B)
    (r : A ⟶ M) (s : B ⟶ N) (h : t ≫ s = (bc).map r ≫ i) (x : Points K A) :
    transport j t x ≫ s.hom.hom = transport j i (x ≫ r.hom.hom) := by
  let a := (Lie.affineBaseChangeEquiv F E A L).symm (Lie.affineMap A j.toAlgHom x)
  have ha : a ≫ ((bc).map r).hom.hom =
      (Lie.affineBaseChangeEquiv F E M L).symm (Lie.affineMap M j.toAlgHom (x ≫ r.hom.hom)) := by
    apply (Lie.affineBaseChangeEquiv F E M L).injective
    unfold a
    rw [affineBaseChangeEquiv_comp_baseChange F E r, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply, Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]
  change (a ≫ t.hom.hom) ≫ s.hom.hom =
    (Lie.affineBaseChangeEquiv F E M L).symm (Lie.affineMap M j.toAlgHom (x ≫ r.hom.hom)) ≫ i.hom.hom
  rw [← ha, Category.assoc, Category.assoc, ← Grp.comp_hom_hom, h, Grp.comp_hom_hom]

variable [IsAffineHom M.X.hom] [IsAffineHom N.X.hom]
private local instance : IsAffineHom (ME).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F E))
  infer_instance

/-- Equivariance of tangent transport for the specific transported point. -/
theorem adjoint (g : Points K M) (x : Additive (lieKernel M K)) :
    transport j i g • Additive.ofMul (scalarTangent i j.toAlgHom x.toMul) =
      Additive.ofMul (scalarTangent i j.toAlgHom (g • x).toMul) := by
  let a := (Lie.affineBaseChangeEquiv F E M L).symm (Lie.affineMap M j.toAlgHom g)
  let B := Lie.kernelBaseChangeLinearEquiv F E M L
  change GroupScheme.adjoint N L (a ≫ i.hom.hom)
      (Lie.targetMapLinear i L (B.symm (lieKernelMapLinear M j.toAlgHom x))) =
    Lie.targetMapLinear i L (B.symm (lieKernelMapLinear M j.toAlgHom (GroupScheme.adjoint M K g x)))
  rw [← lieKernelHomLinear_adjoint, adjoint_naturality]
  apply congrArg (Lie.targetMapLinear i L)
  apply B.injective
  unfold B a
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, MulEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end ScalarPoints

variable [IsAffineHom M.X.hom] [IsAffineHom N.X.hom]
  (j : K ≃ₐ[F] L) (i : (GroupScheme.baseChange (algebraBaseMap F E)).obj M ≅ N)
  {x : Space M} {y : Space N} (hy : scalarLie i x = y)

namespace GeometricLie

variable [LocallyOfFiniteType M.X.hom] [IsGalois F K]
  (g : Transporter (Points K M) (extend K M x))

include hy in
theorem scalarTransporter_smul :
    ScalarPoints.transport j i.hom g.val • (extend L N y).val =
      (extend L N (scalarLie i (endpoint K M x g))).val := by
  have h (v : Space M) : (extend L N (scalarLie i v)).val =
      Additive.ofMul (scalarTangent i.hom j.toAlgHom (extend K M v).val.toMul) :=
    congrArg Additive.ofMul (scalarTangent.rational j.toAlgHom i v).symm
  rw [← hy, h, h, extend_endpoint, ScalarPoints.adjoint]

/-- The extended transporter at a matching rational base point. -/
def scalarTransporter (hy : scalarLie i x = y) (g : Transporter (Points K M) (extend K M x)) :
    Transporter (Points L N) (extend L N y) :=
  ⟨ScalarPoints.transport j i.hom g.val, by
    rw [scalarTransporter_smul j i hy g]
    exact (extend L N _).property⟩

variable [LocallyOfFiniteType N.X.hom] [IsGalois E L]

theorem endpoint_scalarTransporter :
    endpoint L N y (scalarTransporter j i hy g) = scalarLie i (endpoint K M x g) := by
  apply Lie.lieKernelMapLinear_base_injective E L N
  change (extend L N (endpoint L N y (scalarTransporter j i hy g))).val = _
  rw [extend_endpoint]
  exact scalarTransporter_smul j i hy g

end GeometricLie

namespace GeometricLie

variable {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {U : CommGroupScheme (Spec (CommRingCat.of E))}
    (r : T.toGrp ⟶ M) (hr : (Lie.elementCentralizer M x.toMul).IsRepresentedBy r)
    (s : U.toGrp ⟶ N) (hs : (Lie.elementCentralizer N y.toMul).IsRepresentedBy s)

/-- The positive cocycle in the commutative centralizer, before passage to classes. -/
def centralizerCocycle (K : Type u) [Field K] [Algebra F K] (M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom M.X.hom] (x : Space M) (r : T.toGrp ⟶ M)
    (hr : (Lie.elementCentralizer M x.toMul).IsRepresentedBy r)
    (g : Transporter (Points K M) (extend K M x)) : TwistedConjugacy.Cocycle Gal(K/F) (Points K T.toGrp) :=
  mapCocycle (centralizerEquiv K M x r hr).toMonoidHom (centralizerEquiv_smul K M x r hr)
    (transporterCocycle _ _ g)

theorem centralizerCocycle_comp (g : Transporter (Points K M) (extend K M x)) (σ : Gal(K/F)) :
    (centralizerCocycle K M x r hr g).val σ ≫ r.hom.hom = g.val⁻¹ * (σ • g.val) :=
  congrArg Subtype.val ((centralizerEquiv K M x r hr).symm_apply_apply
    ((transporterCocycle _ _ g).val σ))

variable [LocallyOfFiniteType M.X.hom] [IsGalois F K]

theorem scalarTransporter_cocycle (a : baseChanged F E T ≅ U)
    (ha : ScalarTorusCup.groupMap a ≫ s = (bc).map r ≫ i.hom)
    (g : Transporter (Points K M) (extend K M x)) (σ : Gal(L/E)) :
    ScalarPoints.transport (M := T.toGrp) j (ScalarTorusCup.groupMap a)
      ((centralizerCocycle K M x r hr g).val (ScalarPoints.restrict j σ)) =
    (centralizerCocycle L N y s hs (scalarTransporter j i hy g)).val σ := by
  let _ := hs.1
  apply (cancel_mono s.hom.hom).mp
  rw [ScalarPoints.target j i.hom _ r s ha, centralizerCocycle_comp, centralizerCocycle_comp,
    _root_.map_mul, map_inv, ScalarPoints.action]
  rfl

variable [IsAffine M.X.left]

theorem classInvariant_repr (A : LieClassPoints (Points K M) (extend K M x))
    (c : RationalClasses (Points K M) (extend K M x))
    (g : Transporter (Points K M) (extend K M x)) (hc : rationalClass _ _ g = c) :
    (classInvariant K M x r hr A c).val = Quotient.mk _ (centralizerCocycle K M x r hr g) := by
  let h := GaloisPoint.conjugate_isLocallyConstant F K M
  have he : invariant _ _ h (A.repr c) = invariant _ _ h g := by
    obtain ⟨D, hD⟩ := StableOrbit.parametrization Gal(K/F) (Points K M) _ (extend K M x) h
    apply Subtype.ext
    exact (hD (A.repr c)).symm.trans ((congrArg (fun u => (D u).val.val)
      ((A.class_repr c).trans hc.symm)).trans (hD g))
  unfold classInvariant
  rw [he]
  rfl

variable [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom] [IsGalois E L]
    {P : Type u} [Field P] [Algebra F P] [Algebra E P] [IsScalarTower F E P]
    [Algebra P K] [IsScalarTower F P K] [Algebra P L] [IsScalarTower E P L]
    [IsGalois F P] [IsGalois E P]

/-- Restriction along a compatible comparison of the centralizers takes the invariant
of a rational class to the invariant of its scalar extension. -/
theorem scalar_classInvariant (a : baseChanged F E T ≅ U)
    (ha : ScalarTorusCup.groupMap a ≫ s = (bc).map r ≫ i.hom)
    (hj : ∀ z : P, j (algebraMap P K z) = algebraMap P L z)
    (ht : IsSplitTorus (baseChanged F P T).toGrp)
    (A : LieClassPoints (Points K M) (extend K M x)) (B : LieClassPoints (Points L N) (extend L N y))
    (c : RationalClasses (Points K M) (extend K M x)) (d : RationalClasses (Points L N) (extend L N y))
    (hy : scalarLie i x = y) (m : rationalPoints N)
    (hm : endpoint L N y (B.repr d) = m • scalarLie i (endpoint K M x (A.repr c))) :
    (ScalarTorusCup.ofIso a j hj ht).classMap (classInvariant K M x r hr A c) =
      (classInvariant L N y s hs B d).val := by
  let t := scalarTransporter j i hy (A.repr c)
  have hd : rationalClass _ _ t = d := by
    refine Eq.trans (b := rationalClass _ _ (B.repr d)) ?_ (B.class_repr d)
    symm
    apply (rationalClass_eq_iff L N y (B.repr d) t).mpr
    refine ⟨m, ?_⟩
    rw [hm, show endpoint L N y t = _ from endpoint_scalarTransporter j i hy (A.repr c)]
  rw [classInvariant_repr s hs B d t hd]
  change Quotient.mk _ ((ScalarTorusCup.ofIso a j hj ht).cocycle
      (centralizerCocycle K M x r hr (A.repr c))) = _
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  exact scalarTransporter_cocycle j i hy r hr s hs a ha (A.repr c) σ

end GeometricLie
end Langlands.Endoscopy.Weighted
