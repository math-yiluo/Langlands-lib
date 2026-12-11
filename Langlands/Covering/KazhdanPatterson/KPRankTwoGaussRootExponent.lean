import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacters
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussHeckeExtension
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussLineContinuation

/-! # The real exponent of the Gauss root character -/

noncomputable section

set_option autoImplicit false

open Langlands.Covering.GenuineAutomorphic Langlands.Global Langlands.Global.IdeleDensity
open scoped NNReal NumberField

universe u w

namespace Langlands.KazhdanPatterson

open KPRankTwoGaussHecke

variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (FinitePlace K)} {n : ℕ}

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K
local notation "‖" x "‖ᵢ" => (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ))

private theorem gaussLocalAbsoluteValue_powComponents
    {x : Ideles K} (hx : x ∈ sIntegralIdeles S) :
    kpGaussLocalAbsoluteValue (powComponents S n x) = ‖x‖ᵢ ^ n := by
  classical
  have hfinite : (∏ᶠ v : FinitePlace K, ‖coord v x‖) = ∏ v : ↥S, ‖coord v.val x‖ := by
    rw [Finset.prod_coe_sort S (fun v => ‖coord v x‖)]
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    by_contra hvS
    exact hv ((Valued.toNormedField.norm_eq_one_iff
      (Γ₀ := WithZero (Multiplicative ℤ)) (x := coord v x)).mpr (hx v hvS))
  have hinfinite (w : InfinitePlace K) :
      (‖infPart x w‖ ^ n) ^ w.mult = (‖infPart x w‖ ^ w.mult) ^ n := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n]
  simp only [kpGaussLocalAbsoluteValue, powComponents_fst, powComponents_snd,
    Units.val_pow_eq_pow_val, norm_pow, localComponents_snd_val, localComponents_fst_val, hinfinite]
  simp only [Finset.prod_pow, IdeleAbsoluteValue.coe_full]
  change (∏ v : ↥S, ‖coord v.val x‖) ^ n * (∏ w, ‖infPart x w‖ ^ w.mult) ^ n =
    ((∏ w, ‖infPart x w‖ ^ w.mult) * ∏ᶠ v : FinitePlace K, ‖coord v x‖) ^ n
  rw [hfinite, mul_pow, mul_comm]

/-- Pulling a Gauss character back by the local `n`-th powers gives the idele
norm with real exponent `-n σ`. -/
theorem KPGaussSeriesCharacter.IsHeckeExtension.norm_onIdeles
    [IsPrincipalIdealRing R[K, S]] {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K}
    (hχ : φ.IsHeckeExtension χ) {σ : ℝ} (hφ : φ.HasAbsoluteExponent σ) (x : Ideles K) :
    ‖(χ.onIdeles x : ℂ)‖ = ‖x‖ᵢ ^ (-(n : ℝ) * σ) := by
  obtain ⟨a, ha⟩ := exists_mul_mem_sIntegralIdeles (S := S) x
  let y := (diagonalUnits K a)⁻¹ * x
  have hval : IdeleAbsoluteValue.full K y = IdeleAbsoluteValue.full K x := by
    simp [y, map_mul, map_inv]
  have hχy : χ.onIdeles y = χ.onIdeles x := by
    simp [y, map_mul, map_inv]
  have hχ' := eq_of_isHeckeExtension hχ (isHeckeExtension_heckeExtension φ)
  rw [← hχy, hχ']
  change ‖(extendedCharacter φ y : ℂ)‖ = _
  rw [extendedCharacter_of_mem φ y ha, liftedCharacter_apply, hφ,
    gaussLocalAbsoluteValue_powComponents ha, hval, ← Real.rpow_natCast]
  change (‖x‖ᵢ ^ (n : ℝ)) ^ (-σ) = _
  rw [← Real.rpow_mul (IdeleAbsoluteValue.full_pos K x).le]
  ring_nf

/-- The shift by the modulus character subtracts `n` from the real
exponent of the inverse Hecke extension. -/
theorem norm_kpGaussRootCharacter_onIdeles
    [IsPrincipalIdealRing R[K, S]] {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K}
    (hχ : φ.IsHeckeExtension χ) {σ : ℝ} (hφ : φ.HasAbsoluteExponent σ) (x : Ideles K) :
    ‖((kpGaussRootCharacter n χ).onIdeles x : ℂ)‖ = ‖x‖ᵢ ^ ((n : ℝ) * (σ - 1)) := by
  change ‖(↑((χ.onIdeles x)⁻¹ *
    (HeckeCharacter.normPower K (-(n : ℂ))).onIdeles x) : ℂ)‖ = _
  have hpos := IdeleAbsoluteValue.full_pos K x
  rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, hχ.norm_onIdeles hφ,
    HeckeCharacter.normPower_onIdeles, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
    ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
  have hre : (-(n : ℂ)).re = -(n : ℝ) := by simp
  rw [hre]
  ring_nf

variable {A : Type w} [CommGroup A] [NeZero n]
variable {D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A}
variable {c : ℤ}

/-- The inducing exponent difference is `σ - 1` for the rank-two Gauss
root character. Adding a flat parameter increases the difference by the
real part of its root coordinate. -/
theorem kpGaussRoot_exponent_gap
    [IsPrincipalIdealRing R[K, S]] {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K}
    (hχ : φ.IsHeckeExtension χ) {σ : ℝ} (hφ : φ.HasAbsoluteExponent σ)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin 2 → ℝ}
    (hl : IsKPEisensteinExponent D c ω l)
    (hroot : IsKPRootPowerHeckeCharacter D c ω 0 1 (kpGaussRootCharacter n χ))
    (ν : Fin 2 → ℂ) :
    (l 0 + (ν 0).re) - (l 1 + (ν 1).re) = σ + (kpRankTwoRootGap ν).re - 1 := by
  obtain ⟨x, hx⟩ := exists_full_ne_one K
  have he := (Real.rpow_right_inj (IdeleAbsoluteValue.full_pos K x) hx).mp
    ((hroot.norm_onIdeles hl (by decide : (0 : Fin 2) ≠ 1) x).symm.trans
      (norm_kpGaussRootCharacter_onIdeles hχ hφ x))
  have hl' : l 0 - l 1 = σ - 1 := mul_left_cancel₀ (by exact_mod_cast NeZero.ne n) he
  change _ = σ + (ν 0 - ν 1).re - 1
  rw [Complex.sub_re]
  linarith

/-- The part of the Gauss norm region corresponding to a positive
real difference between the two inducing exponents. -/
def kpRankTwoGaussPositiveChamber (σ : ℝ) : Set (Fin 2 → ℂ) :=
  {ν | 1 < σ + (kpRankTwoRootGap ν).re}

/-- In the Gauss positive chamber the real inducing parameters are
strictly ordered. -/
theorem kpRankTwoGaussPositiveChamber_iff
    [IsPrincipalIdealRing R[K, S]] {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K}
    (hχ : φ.IsHeckeExtension χ) {σ : ℝ} (hφ : φ.HasAbsoluteExponent σ)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin 2 → ℝ}
    (hl : IsKPEisensteinExponent D c ω l)
    (hroot : IsKPRootPowerHeckeCharacter D c ω 0 1 (kpGaussRootCharacter n χ))
    (ν : Fin 2 → ℂ) :
    ν ∈ kpRankTwoGaussPositiveChamber σ ↔ l 1 + (ν 1).re < l 0 + (ν 0).re := by
  rw [← sub_pos, kpGaussRoot_exponent_gap hχ hφ hl hroot, sub_pos]
  rfl

end Langlands.KazhdanPatterson
