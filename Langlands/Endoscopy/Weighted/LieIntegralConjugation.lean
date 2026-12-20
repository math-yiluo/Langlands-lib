import Langlands.Endoscopy.Weighted.LieAmbientAction
import Langlands.Endoscopy.Weighted.GeometricLieProof

/-! # Integral torus conjugation on rational Lie vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie
open Nonstandard StableOrbit LieOrbitFactor LieTorusTwist ClassFieldTheory.Local
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

universe u i j

variable {F E K : Type u} [Field F] [Field E] [Algebra F E] [IsGalois F E]
  [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] [IsAlgClosed K]
  {R : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom R.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {x : Fixed K R}
  {d : LieOrbitFactor (Points K R) x (affinePoints T.toGrp (CommAlgCat.of F K))}

/-- The geometric orbit factor restricted to the rational Lie algebra. -/
def LieOrbitFactor.rationalFactor
    (d : LieOrbitFactor (Points K R) x (affinePoints T.toGrp (CommAlgCat.of F K)))
    (Y : Space R) : ℂ := d.factor (extend K R Y).val

namespace LieIntegralChart
variable [IsGalois F K] [LocallyOfFiniteType R.X.hom]
  (hR : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F K)).obj R))
  {D : BasedDatum.{i,j,j}} {A : LieTorusTwist D (E ≃ₐ[F] E)}
  {hc : Subgroup.center (Points K R) ≤ isotropy (Points K R) x}
  (C : LieMatchingChart T A d hc) {M : Type*} [AddCommGroup M] (B : LieAmbientRoots A M)
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (O : LocalField.TopologicalData F E)
  {G : GroupScheme (Spec (CommRingCat.of F))} (H : LocalFieldIntegralModel F G)
  {N : Type u} [Finite N]
  (i : splitTorus (Spec (CommRingCat.of ↥O.Integers)) N ⟶ (lieModelExtension O H).group)
  (b : Module.Basis N ℤ M) (hi : IsClosedSubgroup i)
  (he : ∀ (τ : K ≃ₐ[F] K) q, incl O H i B.action b K (τ • q) =
    GaloisPoint.conjugate F K G τ (incl O H i B.action b K q))

private def transform (g : integralTorus O H i B.action b K) (Y : Space R) : Space R :=
  (fixedEquiv K R).symm ⟨_, C.ambientAd_fixed hR B _ (coordinates_fixed O H i B.action b hi he g)
    (extend K R Y)⟩

private theorem map_transform (g : integralTorus O H i B.action b K) (Y : Space R) :
    lieKernelMapLinear R (Algebra.ofId F K) (transform hR C B O H i b hi he g Y) =
      C.ambientAd hR B (coordinates O H i B.action b K hi g) (lieKernelMapLinear R (Algebra.ofId F K) Y) :=
  congrArg Subtype.val ((fixedEquiv K R).apply_symm_apply _)

private theorem transform_mul (g h : integralTorus O H i B.action b K) (Y : Space R) :
    transform hR C B O H i b hi he (g * h) Y =
      transform hR C B O H i b hi he g (transform hR C B O H i b hi he h Y) := by
  apply Lie.lieKernelMapLinear_base_injective F K R
  rw [map_transform, map_transform, map_transform, map_mul, map_mul, Module.End.mul_apply]

private theorem transform_one (Y : Space R) : transform hR C B O H i b hi he 1 Y = Y := by
  apply Lie.lieKernelMapLinear_base_injective F K R
  rw [map_transform, map_one, map_one, Module.End.one_apply]

/-- Forward conjugation on the rational Lie algebra, obtained by descent
    of the adjoint action in root coordinates. -/
def conjugation (g : integralTorus O H i B.action b K) : Space R ≃ₗ⁅F⁆ Space R where
  toFun := transform hR C B O H i b hi he g
  invFun := transform hR C B O H i b hi he g⁻¹
  left_inv Y := by rw [← transform_mul, inv_mul_cancel, transform_one]
  right_inv Y := by rw [← transform_mul, mul_inv_cancel, transform_one]
  map_add' Y Z := by
    apply Lie.lieKernelMapLinear_base_injective F K R
    rw [map_transform, map_add, map_add, map_add, map_transform, map_transform]
  map_smul' c Y := by
    apply Lie.lieKernelMapLinear_base_injective F K R
    rw [map_transform, LinearMap.map_smulₛₗ, map_smul, LinearMap.map_smulₛₗ, map_transform]
    rfl
  map_lie' {Y Z} := by
    apply Lie.lieKernelMapLinear_base_injective F K R
    rw [map_transform, Lie.lieKernelMapLinear_lie, Lie.lieKernelMapLinear_lie, map_transform,
      map_transform]
    obtain ⟨t, ht⟩ := C.projectRoots_lift B _ (coordinates_fixed O H i B.action b hi he g)
    rw [C.ambientAd_eq hR B _ t.val ht, C.ambientAd_eq hR B _ t.val ht, C.ambientAd_eq hR B _ t.val ht]
    exact Lie.adjoint_lie K t.val _ _

theorem extend_conjugation (g : integralTorus O H i B.action b K)
    (t : Points K R) (ht : C.projectRoots B.action B.incl (coordinates O H i B.action b K hi g) =
      QuotientGroup.mk' (Subgroup.center (Points K R)) t) (Y : Space R) :
    (extend K R (conjugation hR C B O H i b hi he g Y)).val = t • (extend K R Y).val :=
  (map_transform hR C B O H i b hi he g Y).trans (C.ambientAd_eq hR B _ t ht _)

theorem conjugation_mul (g h : integralTorus O H i B.action b K) (Y : Space R) :
    conjugation hR C B O H i b hi he (g * h) Y =
      conjugation hR C B O H i b hi he g (conjugation hR C B O H i b hi he h Y) :=
  transform_mul hR C B O H i b hi he g h Y

theorem factor_conjugation (g : integralTorus O H i B.action b K) (Y : Space R) :
    d.rationalFactor (conjugation hR C B O H i b hi he g Y) =
      (character C B O H i b hi he g : ℂ) * d.rationalFactor Y := by
  obtain ⟨t, ht⟩ := C.projectRoots_lift B _ (coordinates_fixed O H i B.action b hi he g)
  unfold rationalFactor
  rw [extend_conjugation hR C B O H i b hi he g t.val ht, d.factor_adjoint hc t,
    character_eq C B O H i b hi he g t ht]

theorem factor_conjugation_inv (g : integralTorus O H i B.action b K) (Y : Space R) :
    d.rationalFactor ((conjugation hR C B O H i b hi he g).symm Y) =
      ((character C B O H i b hi he g : ℂ)⁻¹) * d.rationalFactor Y := by
  have h := factor_conjugation hR C B O H i b hi he g⁻¹ Y
  rw [map_inv, Units.val_inv_eq_inv_val] at h
  exact h

end LieIntegralChart
end Langlands.Endoscopy.Weighted
