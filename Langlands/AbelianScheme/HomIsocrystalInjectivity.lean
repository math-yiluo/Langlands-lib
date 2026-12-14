import Langlands.AbelianScheme.HomTowerInjectivity
import Langlands.Geometry.FormalGroup.DieudonneRationalRealization
import Mathlib.RingTheory.Flat.Localization

/-! # Rational p-adic faithfulness of the contravariant realization -/

noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]
local notation "R" => CommRingCat.of k

namespace AbelianScheme
variable (A B : AbelianScheme (Spec (CommRingCat.of k))) (p)
local notation "P" => rationalPDivisibleGroupFunctor R p

/-- Extend the integral tower comparison to the fraction field, reordering
the two scalar extensions in the source. -/
def rationalHomTowerMap : ℚ_[p] ⊗[ℚ] Hom0 A B →ₗ[ℚ_[p]]
    PDivisibleGroup.RationalHom (A.pDivisibleGroup p) (B.pDivisibleGroup p) :=
  ((homTowerMap A B p).baseChange ℚ_[p]).comp
    ((cancelBaseChange ℤ ℚ ℚ_[p] ℚ_[p] (A ⟶ B)).trans
      (cancelBaseChange ℤ ℤ_[p] ℚ_[p] ℚ_[p] (A ⟶ B)).symm).toLinearMap

theorem rationalHomTowerMap_injective : Function.Injective (rationalHomTowerMap p A B) :=
  (Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[p]) _
    (homTowerMap_injective A B p)).comp (LinearEquiv.injective _)

theorem rationalHomTowerMap_tmul (a : ℚ_[p]) (f : Hom0 A B) :
    rationalHomTowerMap p A B (a ⊗ₜ[ℚ] f) = a • (P).map
      (f : Rationalization.of A ⟶ Rationalization.of B) := by
  let : (P).Additive := by unfold rationalPDivisibleGroupFunctor; infer_instance
  let F : Hom0 A B →+ PDivisibleGroup.RationalHom (A.pDivisibleGroup p) (B.pDivisibleGroup p) :=
    (P).mapAddHom (X := Rationalization.of A) (Y := Rationalization.of B)
  change _ = a • F f
  induction f using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, map_add, smul_add]
  | tmul q g =>
    have he : q ⊗ₜ[ℤ] g = q • homToHom0 g := by
      rw [homToHom0_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hg : F (homToHom0 g) = PDivisibleGroup.RationalHom.ofHom
        ((pDivisibleGroupFunctor R p).map g) := rationalPDivisibleGroupFunctor_map_homToHom0 p g
    rw [he, map_rat_smul, hg, TensorProduct.tmul_smul]
    unfold rationalHomTowerMap
    erw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply, homToHom0_apply,
      cancelBaseChange_tmul ℤ ℚ ℚ_[p], one_smul, cancelBaseChange_symm_tmul ℤ ℤ_[p] ℚ_[p],
      LinearMap.baseChange_tmul,
      homTowerMap_tmul, one_smul, PDivisibleGroup.RationalHom.ofHom_apply,
      TensorProduct.smul_tmul']
    have hs : q • a = a • q • (1 : ℚ_[p]) := by rw [smul_comm a, smul_eq_mul, mul_one]
    exact congrArg (fun b : ℚ_[p] => b ⊗ₜ[ℤ_[p]] (pDivisibleGroupFunctor R p).map g) hs

end AbelianScheme

namespace DieudonneRealization
open DieudonneModule
variable [CharP k p] [PerfectRing k p] (D : DieudonneRealization p k)
    {G H : PDivisibleGroup (CommRingCat.of k) p}
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)

theorem rationalMap_smul (a : ℚ_[p]) (f : PDivisibleGroup.RationalHom G H) :
    D.rationalMap (a • f) = padicToWittFraction p k a • D.rationalMap f := by
  induction f using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul b g => rw [TensorProduct.smul_tmul', smul_eq_mul, rationalMap_tmul, rationalMap_tmul,
      map_mul, mul_smul]

theorem rationalMap_injective : Function.Injective (D.rationalMap (G := G) (H := H)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n, f, hf⟩ := PDivisibleGroup.RationalHom.exists_pPower_ofHom x
  have hz := congrArg D.rationalMap hf
  rw [rationalMap_smul, hx, smul_zero, rationalMap_ofHom] at hz
  have he : f = 0 := by
    apply (D.mapHom G H).injective
    rw [map_zero]
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    apply (TensorProduct.lid W (D.obj G).X).symm.injective
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := (D.obj G).X)
      (Algebra.linearMap W L) (IsFractionRing.injective W L)
    have h := DFunLike.congr_fun hz.symm ((1 : L) ⊗ₜ[W] y)
    change ((D.mapHom G H f).val.baseChange L) _ = 0 at h
    rw [LinearMap.baseChange_tmul] at h
    change algebraMap W L 1 ⊗ₜ[W] _ = algebraMap W L 1 ⊗ₜ[W] (0 : (D.obj G).X)
    rw [map_one, TensorProduct.tmul_zero]
    exact h
  rw [he, map_zero] at hf
  exact (smul_eq_zero.mp hf).resolve_left (pow_ne_zero _
    ((map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr PadicInt.irreducible_p.ne_zero))

end DieudonneRealization
end Langlands
