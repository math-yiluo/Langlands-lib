import Langlands.Stabilization.Geometric.Descent.ParameterNormalizer

/-! # Galois action on the Weyl group of the dual model -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.KottwitzBoundaryProof

variable {F : Type} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  (M : DualModel F G L) (a : Choice F G)
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "T" => centreRep (Elliptic.torusAction a)

private def torusEquiv : Γ →* (T ≃ₗ[ℤ] T) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ T).toMonoidHom.comp (T).ρ.asGroupHom

private theorem torusEquiv_conj (σ : Γ) (w : T ≃ₗ[ℤ] T) (z : T) :
    (T).ρ σ (w • z) = (torusEquiv a σ * w * (torusEquiv a σ)⁻¹) • (T).ρ σ z := by
  change torusEquiv a σ • (w • z) = _ • (torusEquiv a σ • z)
  rw [mul_smul, inv_smul_smul, mul_smul]

private theorem torusEquiv_preserves (σ : Γ) (w : T ≃ₗ[ℤ] T) (hw : w ∈ matrixWeyl M a) :
    torusEquiv a σ * w * (torusEquiv a σ)⁻¹ ∈ matrixWeyl M a := by
  obtain ⟨x, hx⟩ := hw
  obtain ⟨g, hg, he⟩ := (M.isDual a).2.2.2.2.2 σ
  exact ⟨_, hx.conjugated hg he (torusEquiv_conj a σ w)⟩

private theorem torusEquiv_normalizes (σ : Γ) :
    torusEquiv a σ ∈ Subgroup.normalizer (matrixWeyl M a) := by
  rw [Subgroup.mem_normalizer_iff]
  exact fun w => ⟨torusEquiv_preserves M a σ w, fun h => by
    simpa [mul_assoc] using torusEquiv_preserves M a σ⁻¹ _ h⟩

/-- Galois conjugation on the Weyl group, defined entirely by the action on
 the torus. The matrix lifts serve to prove that this preserves the group. -/
def matrixGalois : Γ →* MulAut (matrixWeyl M a) :=
  (matrixWeyl M a).normalizerMonoidHom.comp
    ((torusEquiv a).codRestrict _ (torusEquiv_normalizes M a))

theorem matrixGalois_compatible (σ : Γ) (w : matrixWeyl M a) (z : T) :
    (T).ρ σ (w • z) = matrixGalois M a σ w • (T).ρ σ z := torusEquiv_conj a σ w.val z

variable [NumberField F] (hG : IsConnectedReductive G)

theorem matrixWeyl_fixes (w : matrixWeyl M a) (b : dualCentreRep hG) :
    w • (centreInTorus hG a).hom b = (centreInTorus hG a).hom b := by
  obtain ⟨x, hx⟩ := (matrixWeyl_full M a).lift w
  apply point_injective M a
  rw [← hx.2]
  change x * centreMatrix hG a M b * x⁻¹ = centreMatrix hG a M b
  rw [Subgroup.mem_centralizer_iff.mp (centreMatrix_mem hG a M b).2 x hx.1,
    mul_inv_cancel_right]

variable {M a} {t : centreRep (Elliptic.torusAction a)} {D : GaloisEllipticDatum F L}

/-- The central displacement of a realized point follows from the central
 values of the cocycle of the datum. -/
theorem Realizes.stable (h : Realizes a M t D) (σ : Γ) :
    ∃ b, (T).ρ σ t = t + (centreInTorus hG a).hom b := by
  obtain ⟨b, hb⟩ := (centreMatrix_range hG a M _).mpr (D.D.isCocycle.2.1 σ)
  have he : t = (centreInTorus hG a).hom b + (T).ρ σ t := by
    apply point_injective M a
    rw [point_add]
    change point M a t = centreMatrix hG a M b * _
    rw [hb, realizes_cocycle a M h]
    unfold PairLift.cocycle
    rw [map_mul, show M.embed a (PairLift.act a σ (mulPoint a t))⁻¹ =
        (M.embed a (PairLift.act a σ (mulPoint a t)))⁻¹ from
      map_inv (M.embed a) (PairLift.act a σ (mulPoint a t))]
    exact (inv_mul_cancel_right (point M a t) (point M a ((T).ρ σ t))).symm
  exact ⟨-b, by rw [map_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm, ← he]⟩

theorem Realizes.inner_fixes (h : Realizes a M t D) (w : matrixWeyl M a)
    (hw : w ∈ innerWeyl M a D (matrixWeyl M a)) : w • t = t := by
  obtain ⟨x, hx, he⟩ := hw
  have hc : x ∈ connectedComponentIn {g | g ∈ L.dual ∧ D.D.s * g = g * D.D.s} 1 := by
    rw [← D.D.dual_eq]
    exact hx
  have hs : D.D.s * x = x * D.D.s := (connectedComponentIn_subset _ _ hc).2
  have ht : D.D.s = point M a t := h.1
  apply point_injective M a
  rw [← he.2, ← ht, ← hs, mul_inv_cancel_right]

theorem Realizes.inner_invariant (h : Realizes a M t D) (σ : Γ) (w : matrixWeyl M a)
    (hw : w ∈ innerWeyl M a D (matrixWeyl M a)) :
    matrixGalois M a σ w ∈ innerWeyl M a D (matrixWeyl M a) := by
  obtain ⟨x, hx, he⟩ := hw
  obtain ⟨g, hg, hg'⟩ := h.2.2 σ
  exact ⟨_, ExtensionDatum.conj_mem_dual_of_mem hg hx,
    he.conjugated (D.D.le hg) hg' (matrixGalois_compatible M a σ w)⟩

/-- Weyl data of a realized parameter for any intermediate subgroup fixing
 the point and containing the connected endoscopic Weyl subgroup. -/
def Realizes.weyl (h : Realizes a M t D) (J : Subgroup (matrixWeyl M a))
    (hle : innerWeyl M a D (matrixWeyl M a) ≤ J) (hfix : ∀ w ∈ J, w • t = t) :
    WeylData (centreInTorus hG a) (matrixWeyl M a) where
  injective := centreInTorus_injective hG a
  fixes := matrixWeyl_fixes M a hG
  gal := matrixGalois M a
  compatible := matrixGalois_compatible M a
  s := t
  stable := h.stable hG
  connected := innerWeyl M a D (matrixWeyl M a)
  intersection := J
  le := hle
  centralizes := hfix
  invariant := h.inner_invariant

variable {A : GaloisEllipticTriple F L}

theorem Realizes.models (h : Realizes a M t A.toGaloisEllipticDatum)
    (J : Subgroup (matrixWeyl M a))
    (hle : innerWeyl M a A.toGaloisEllipticDatum (matrixWeyl M a) ≤ J)
    (hfix : ∀ w ∈ J, w • t = t) : (h.weyl hG J hle hfix).Models M A :=
  ⟨matrixWeyl_full M a, h, rfl⟩

/-- The outer group itself needs no ambient intersection. -/
noncomputable def Realizes.outerEquiv (h : Realizes a M t A.toGaloisEllipticDatum) :
    (h.weyl hG _ le_rfl h.inner_fixes).descendantOuter ≃ A.D.Out :=
  (h.models hG _ le_rfl h.inner_fixes).outerEquiv

end Langlands.Stabilization.Geometric.Descent.Parameter
