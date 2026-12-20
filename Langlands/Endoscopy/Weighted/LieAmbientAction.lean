import Langlands.Endoscopy.Weighted.LieGeometricAdjoint
import Langlands.Endoscopy.Weighted.LieIntegralCharacter
import Langlands.GroupScheme.Lie.WeightSupportGalois

/-! # Ambient torus conjugation on the geometric Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open Nonstandard ConnectedCentreDatum StableOrbit LieOrbitFactor LieLatticePoints LieTorusTwist
open Multiplicative
open scoped _root_.CategoryTheory.MonObj

universe u i j

variable {F E K : Type u} [Field F] [Field E] [Algebra F E] [IsGalois F E]
  [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] [IsAlgClosed K]
  {R : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom R.X.hom]
  (hR : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F K)).obj R))
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {D : BasedDatum.{i,j,j}} {A : LieTorusTwist D (E ≃ₐ[F] E)}

include hR in
theorem GeometricLie.center_isotropy (x : Fixed K R) :
    Subgroup.center (Points K R) ≤ isotropy (Points K R) x :=
  fun _ hg => center_smul K R hR hg x.val

namespace LieMatchingChart

variable {x : Fixed K R}
  {d : LieOrbitFactor (Points K R) x (affinePoints T.toGrp (CommAlgCat.of F K))}
  {hc : Subgroup.center (Points K R) ≤ isotropy (Points K R) x}
  (C : LieMatchingChart T A d hc) {M : Type*} [AddCommGroup M] (B : LieAmbientRoots A M)

/-- Conjugation on the Lie algebra by restriction of the ambient torus point
    to the pinned root lattice. -/
def ambientAd : LieLatticePoints (galoisMap F E K) K B.action →*
    Module.End K (Additive (lieKernel R K)) :=
  (adjointQuotient K R hR).comp (C.projectRoots B.action B.incl)

theorem ambientAd_eq (p : LieLatticePoints (galoisMap F E K) K B.action)
    (t : Points K R) (ht : C.projectRoots B.action B.incl p =
      QuotientGroup.mk' (Subgroup.center (Points K R)) t) (Y : Additive (lieKernel R K)) :
    C.ambientAd hR B p Y = t • Y := by
  rw [ambientAd, MonoidHom.comp_apply, ht, adjointQuotient_mk]

theorem ambientAd_weight (α : Q D) {Y : Additive (lieKernel R K)}
    (hY : ∀ a, C.pin a • Y = ((coords _ _ A.pinned.weights a (ofAdd α.val) : Kˣ) : K) • Y)
    (p : LieLatticePoints (galoisMap F E K) K B.action) :
    C.ambientAd hR B p Y = ((coords _ _ B.action p (ofAdd (B.incl α)) : Kˣ) : K) • Y := by
  obtain ⟨a, ha⟩ := roots_surjective A K
    ((coords _ _ B.action p).comp B.incl.toAddMonoidHom.toMultiplicative)
  have ht := (congrArg C.adjointTorus ha.symm).trans (C.adjointTorus_roots a)
  have hv : coords _ _ A.pinned.weights a (ofAdd α.val) = coords _ _ B.action p (ofAdd (B.incl α)) :=
    DFunLike.congr_fun ha (ofAdd α)
  rw [C.ambientAd_eq hR B p (C.pin a) ht, hY, hv]

section
local instance : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj R).X.hom := by
  change IsAffineHom (Limits.pullback.snd R.X.hom (algebraBaseMap F K))
  infer_instance

/-- On a geometric weight space the ambient action is the corresponding character
    pulled back along the inclusion of the root lattice. -/
theorem ambientAd_weightSpace (α : Q D) {P : CommGroupScheme (Spec (CommRingCat.of K))}
    (j : P.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj R)
    (χ : characterLattice P)
    (hp : ∀ a, ∃ t : Lie.AffinePoints P.toGrp K,
      C.pin a = Lie.affineBaseChangeEquiv F K R K (t ≫ j.hom.hom) ∧
        Lie.characterValue χ t = coords _ _ A.pinned.weights a (ofAdd α.val))
    {Y : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj R) K)}
    (hY : Y ∈ weightSpace j χ) (p : LieLatticePoints (galoisMap F E K) K B.action) :
    C.ambientAd hR B p (Lie.kernelBaseChangeLinearEquiv F K R K Y) =
      ((coords _ _ B.action p (ofAdd (B.incl α)) : Kˣ) : K) • Lie.kernelBaseChangeLinearEquiv F K R K Y := by
  apply C.ambientAd_weight hR B α _ p
  intro a
  obtain ⟨t, ht, hv⟩ := hp a
  let RK := (GroupScheme.baseChange (algebraBaseMap F K)).obj R
  have hid : lieKernelMapLinear RK (Algebra.ofId (CommRingCat.of K) K) Y = Y := by
    have he : Algebra.ofId (CommRingCat.of K) K = AlgHom.id (CommRingCat.of K) K :=
      AlgHom.ext fun _ => rfl
    rw [he]
    exact Lie.kernelCoefficientMap_id RK Y
  have hw := hY K t
  rw [hid, hv] at hw
  rw [ht]
  exact (Lie.kernelBaseChangeLinearEquiv_adjoint F K R (A := K) (t ≫ j.hom.hom) Y).symm.trans
    ((congrArg (Lie.kernelBaseChangeLinearEquiv F K R K) hw).trans
      (map_smul (Lie.kernelBaseChangeLinearEquiv F K R K) _ _))
end

/-- A fixed ambient point preserves rationality of Lie vectors. -/
theorem ambientAd_fixed (p : LieLatticePoints (galoisMap F E K) K B.action)
    (hp : ∀ τ : K ≃ₐ[F] K, τ • p = p) (Y : Fixed K R) (τ : K ≃ₐ[F] K) :
    τ • C.ambientAd hR B p Y.val = C.ambientAd hR B p Y.val := by
  obtain ⟨t, ht⟩ := C.projectRoots_lift B p hp
  have he : τ • t.val = t.val * (t.val⁻¹ * (τ • t.val)) := (mul_inv_cancel_left _ _).symm
  rw [C.ambientAd_eq hR B p t.val ht, smul_distrib_smul, Y.property, he, mul_smul,
    center_smul K R hR (t.property τ)]

end LieMatchingChart
end Langlands.Endoscopy.Weighted
