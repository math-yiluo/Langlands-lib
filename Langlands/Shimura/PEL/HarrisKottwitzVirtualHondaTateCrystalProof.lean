import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateTowerProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateCrystal

/-! # Clearing denominators on the p-adic Hom space -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Langlands Langlands.AbelianScheme
open scoped TensorProduct Padic nonZeroDivisors
open TensorProduct.AlgebraTensorModule Langlands.DieudonneModule

namespace Langlands.Shimura.PEL.KottwitzPointCount

private theorem reflect_zero {R K M N : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module.Free R N] (f : M →ₗ[R] N)
    (hf : f.baseChange K = 0) : f = 0 := by
  ext x
  let j := TensorProduct.mk R K N 1
  let : IsLocalizedModule R⁰ j := IsLocalization.tensorProduct_isLocalizedModule R⁰ K
  have h : j (f x) = j 0 := by
    have H := DFunLike.congr_fun hf ((1 : K) ⊗ₜ[R] x)
    rw [LinearMap.baseChange_tmul, LinearMap.zero_apply] at H
    rw [map_zero]
    exact H
  obtain ⟨a, ha⟩ := (IsLocalizedModule.eq_iff_exists R⁰ j).mp h
  change (a : R) • f x = (a : R) • (0 : N) at ha
  rw [smul_zero] at ha
  exact (smul_eq_zero.mp ha).resolve_left (nonZeroDivisors.ne_zero a.property)

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [CharP k p] [PerfectRing k p] (D : DieudonneRealization p k)
    (A B : AbelianScheme (Spec (CommRingCat.of k)))

local notation "F" => pDivisibleGroupFunctor (CommRingCat.of k) p
local notation "K" => FractionRing (WittVector p k)

/-- Clear p-adic denominators to apply integral tower injectivity. -/
theorem virtualCrystalInjection : VirtualCrystalInjectionStatement p D A B := by
  intro L hL
  let f : (A ⟶ B) →ₗ[ℤ] ((F).obj A ⟶ (F).obj B) := (F).mapAddHom.toIntLinearMap
  let T := f.liftBaseChange ℤ_[p]
  let e := (cancelBaseChange ℤ ℤ_[p] ℚ_[p] ℚ_[p] (A ⟶ B)).trans
    (cancelBaseChange ℤ ℚ ℚ_[p] ℚ_[p] (A ⟶ B)).symm
  let j := TensorProduct.mk ℤ_[p] ℚ_[p] (ℤ_[p] ⊗[ℤ] (A ⟶ B)) 1
  let : IsLocalizedModule (ℤ_[p])⁰ j := IsLocalization.tensorProduct_isLocalizedModule (ℤ_[p])⁰ ℚ_[p]
  have he (x : ℤ_[p] ⊗[ℤ] (A ⟶ B)) : L (e (j x)) =
      (D.mapHom _ _ (T x)).val.baseChange K := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy, map_add, map_add]
      exact (LinearMap.baseChange_add _ _).symm
    | tmul a g =>
      have hj : e (j (a ⊗ₜ[ℤ] g)) = algebraMap ℤ_[p] ℚ_[p] a ⊗ₜ[ℚ] homToHom0 g := by
        simp only [e, j, TensorProduct.mk_apply, LinearEquiv.trans_apply, cancelBaseChange_tmul,
          cancelBaseChange_symm_tmul, Algebra.smul_def, mul_one]
        rfl
      rw [hj, hL, padicToWittFraction_algebraMap]
      simp only [T, LinearMap.liftBaseChange_tmul, map_smul]
      change padicIntToWittFraction p k a • (D.mapHom _ _ ((F).map g)).val.baseChange K =
        (padicToWitt p k a • (D.mapHom _ _ ((F).map g)).val).baseChange K
      rw [LinearMap.baseChange_smul, ← algebraMap_smul K (padicToWitt p k a)]
      rfl
  apply (injective_iff_map_eq_zero L).mpr
  intro z hz
  obtain ⟨⟨x, a⟩, ha⟩ := IsLocalizedModule.surj (ℤ_[p])⁰ j (e.symm z)
  change (a : ℤ_[p]) • e.symm z = j x at ha
  have hscalar (b : ℚ_[p]) (w : ℚ_[p] ⊗[ℚ] Hom0 A B) :
      L (b • w) = padicToWittFraction p k b • L w := by
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
    | tmul c u =>
      induction u using TensorProduct.inductionOn with
      | add u v hu hv => rw [TensorProduct.tmul_add, smul_add, map_add, hu, hv, map_add, smul_add]
      | tmul q g =>
        have hq : q ⊗ₜ[ℤ] g = q • homToHom0 g := by
          change _ = q • ((1 : ℚ) ⊗ₜ[ℤ] g)
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hq, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, hL, hL,
          map_mul, mul_smul]
  rw [← IsScalarTower.algebraMap_smul ℚ_[p]] at ha
  have hzero := he x
  rw [← ha, map_smul, LinearEquiv.apply_symm_apply, hscalar, hz, smul_zero] at hzero
  have hx : x = 0 := by
    apply (virtualTowerInjection p A B)
    change T x = T 0
    rw [map_zero]
    apply (D.mapHom _ _).injective
    rw [map_zero]
    exact Subtype.ext (reflect_zero _ hzero.symm)
  rw [hx, map_zero] at ha
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr
    (nonZeroDivisors.ne_zero a.property)
  exact e.symm.injective (((smul_eq_zero.mp ha).resolve_left hn).trans (map_zero e.symm).symm)

end Langlands.Shimura.PEL.KottwitzPointCount
