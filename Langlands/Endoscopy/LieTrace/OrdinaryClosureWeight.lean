import Langlands.Endoscopy.Weighted.ScalarInvariant
import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.Endoscopy.Cover.FiniteFieldChange
import Langlands.Geometry.Building.KPZeroDatumConstruction
import Langlands.GroupScheme.GaloisPointTransitivity

/-! # Ordinary class weights under a change of separable closure -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme RationalLie StableOrbit LocalDuality
open GroupScheme.Lie GroupScheme.TorusPointsTensorGalois Multiplicative
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

universe u
variable {F : Type u} [Field F] (K L : Type u) [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Restrict Galois elements and extend points, leaving the finite splitting field and
its cocharacter lattice unchanged. -/
def ScalarTorusCup.ofTower (P : Type u) [Field P] [Algebra F P] [IsGalois F P]
    [Algebra P K] [Algebra P L] [IsScalarTower F P K] [IsScalarTower F P L]
    [IsScalarTower P K L] [Normal F K] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine T.X.left] : ScalarTorusCup P K L T T where
  cup := ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩
  restrict := AlgEquiv.restrictNormalHom K
  finite := by
    intro σ
    change (σ.restrictNormal K).restrictNormal P = σ.restrictNormal P
    ext v
    apply (algebraMap P L).injective
    rw [AlgEquiv.restrictNormal_commutes, IsScalarTower.algebraMap_apply P K L,
      IsScalarTower.algebraMap_apply P K L, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictNormal_commutes]
  points := GaloisPoint.relativeExtend F K L T.toGrp
  action := GaloisPoint.relativeExtend_conjugate F K L T.toGrp
  pure := by
    intro x ν
    apply (GaloisPoint.coordinates F T.toGrp L).injective
    ext a
    simp only [GaloisPoint.coordinates_relativeExtend]
    exact (IsScalarTower.algebraMap_apply P K L _).symm

namespace GeometricLie

variable {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
  [LocallyOfFiniteType M.X.hom] [IsGalois F K] {x : Space M}
  (g : Transporter (Points K M) (extend K M x))

theorem towerTransporter_smul :
    GaloisPoint.relativeExtend F K L M g.val • (extend L M x).val =
      (extend L M (endpoint K M x g)).val := by
  have h := congrArg (lieKernelMapLinear M (IsScalarTower.toAlgHom F K L))
    (extend_endpoint K M x g)
  change lieKernelMapLinear M _ (lieKernelMapLinear M (Algebra.ofId F K) _) =
    lieKernelMapLinear M _ (adjoint M K g.val (lieKernelMapLinear M (Algebra.ofId F K) x)) at h
  have he (v : Space M) : lieKernelMapLinear M (IsScalarTower.toAlgHom F K L)
      (lieKernelMapLinear M (Algebra.ofId F K) v) = lieKernelMapLinear M (Algebra.ofId F L) v := by
    have hf : (IsScalarTower.toAlgHom F K L).comp (Algebra.ofId F K) = Algebra.ofId F L :=
      AlgHom.ext fun a => (IsScalarTower.toAlgHom F K L).commutes a
    exact (congrArg Additive.ofMul (lieKernelMap_comp M (Algebra.ofId F K)
      (IsScalarTower.toAlgHom F K L) v.toMul)).symm.trans
      (congrArg (fun a : F →ₐ[F] L => lieKernelMapLinear M a v) hf)
  rw [adjoint_naturality, he, he] at h
  exact h.symm

/-- A transporter with its point extended along the tower. -/
def towerTransporter (g : Transporter (Points K M) (extend K M x)) :
    Transporter (Points L M) (extend L M x) :=
  ⟨GaloisPoint.relativeExtend F K L M g.val, by
    rw [towerTransporter_smul K L g]
    exact (extend L M _).property⟩

variable [IsGalois F L]

theorem endpoint_towerTransporter : endpoint L M x (towerTransporter K L g) = endpoint K M x g := by
  apply lieKernelMapLinear_base_injective F L M
  change (extend L M (endpoint L M x (towerTransporter K L g))).val = _
  rw [extend_endpoint]
  exact towerTransporter_smul K L g

variable [IsAffine M.X.left] (j : T.toGrp ⟶ M)
    (hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j)

omit [IsGalois F L] in
theorem towerTransporter_cocycle (σ : Gal(L/F)) :
    GaloisPoint.relativeExtend F K L T.toGrp ((centralizerCocycle K M x j hj g).val
      (σ.restrictNormal K)) = (centralizerCocycle L M x j hj (towerTransporter K L g)).val σ := by
  let _ := hj.1
  apply (cancel_mono j.hom.hom).mp
  rw [centralizerCocycle_comp]
  have h (t : Points K T.toGrp) : GaloisPoint.relativeExtend F K L T.toGrp t ≫ j.hom.hom =
      GaloisPoint.relativeExtend F K L M (t ≫ j.hom.hom) := Category.assoc _ _ _
  rw [h, centralizerCocycle_comp, map_mul, map_inv]
  exact congrArg (fun a => (GaloisPoint.relativeExtend F K L M g.val)⁻¹ * a)
    (GaloisPoint.relativeExtend_conjugate F K L M σ g.val)

variable [IsAffine T.X.left] (A : LieClassPoints (Points K M) (extend K M x))
  (B : LieClassPoints (Points L M) (extend L M x))
  (a : RationalClasses (Points K M) (extend K M x))
  (b : RationalClasses (Points L M) (extend L M x))
  (hab : endpoint L M x (B.repr b) ∈ MulAction.orbit (rationalPoints M) (endpoint K M x (A.repr a)))

include hab in
theorem classInvariant_tower (P : Type u) [Field P] [Algebra F P] [IsGalois F P]
    [Algebra P K] [Algebra P L] [IsScalarTower F P K] [IsScalarTower F P L] [IsScalarTower P K L] :
    (ScalarTorusCup.ofTower K L P T).classMap (classInvariant K M x j hj A a) =
      (classInvariant L M x j hj B b).val := by
  have hb : rationalClass _ _ (towerTransporter K L (A.repr a)) = b := by
    symm
    rw [← B.class_repr b, rationalClass_eq_iff, endpoint_towerTransporter]
    exact hab
  unfold ScalarTorusCup.classMap
  rw [classInvariant_repr j hj A a _ (A.class_repr a), classInvariant_repr j hj B b _ hb]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  exact towerTransporter_cocycle K L (A.repr a) j hj σ

include hab in
theorem classWeight_tower [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsSepClosure F K] [IsSepClosure F L] (ht : IsTorus T.toGrp)
    {d : TorusH1 F K T ≃* TorusClasses F K T} (hd : IsTorusClassMap F K T d)
    {e : TorusH1 F L T ≃* TorusClasses F L T} (he : IsTorusClassMap F L T e)
    (κ : fixedDual (torusAction F K T)) (κ' : fixedDual (torusAction F L T))
    (hκ : ∀ ν, κ'.val (ofAdd (cocharacterLattice.towerExtension F K L T ν)) = κ.val (ofAdd ν)) :
    classWeight L M x j hj B e κ' b = classWeight K M x j hj A d κ a := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨P, hP, hgal, hs⟩ := Geometry.Building.exists_finiteGaloisSplittingField_inside K T.toGrp ht
  have : ValuativeExtension F F := ⟨fun _ _ => Iff.rfl⟩
  have hv := (ScalarTorusCup.ofTower K L P T).value (show Continuous (algebraMap F F) from continuous_id)
    ht ht hs hs κ κ' (fun ν => by
      change κ.val (ofAdd (cocharacterLattice.towerExtension F P K T ν)) =
        κ'.val (ofAdd (cocharacterLattice.towerExtension F P L T ν))
      rw [← hκ, Cover.towerExtension_towerExtension])
    (classInvariant_tower K L j hj A B a b hab P) hd he
  rw [Module.finrank_self, pow_one] at hv
  exact congrArg Units.val hv

end GeometricLie
end Langlands.Endoscopy.Weighted
