import Langlands.Global.AdelicGLIwasawaWeights
import Langlands.Global.AdelicRepresentationHeightPropernessProof

/-! # Right-translation height bounds for adelic spherical Iwasawa weights -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.PrimitiveAdelicHeight

open GeneralLinear NumberField Set
open AdelicMatrixHeight (one_le_height height_mul_le)
open MatrixInverseHeight (entry_le_localMaximum localMaximum_nonneg)
open scoped NNReal

universe u

variable (F : Type u) [Field F] [NumberField F] (r : ℕ)

local notation "H" => AdelicMatrixHeight.height F r
local notation "B" => upperTriangularSubgroup r (Adeles F)
local notation:max "valℝ" x:arg => (((x : ℝ≥0ˣ) : ℝ≥0) : ℝ)

/-- The idelic norm of an invertible matrix entry is bounded by the adelic matrix height. -/
theorem ideleNorm_le_matrixHeight_of_entry (hr : 0 < r) (g : AdelicGL F r) (i j : Fin r)
    (x : Ideles F) (hx : x.val = g i j) :
    valℝ (IdeleAbsoluteValue.full F x) ≤ H g := by
  rw [IdeleAbsoluteValue.coe_full, AdelicMatrixHeight.height]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ => norm_nonneg _)
    (Finset.prod_nonneg fun _ _ => pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (localMaximum_nonneg _ _)) _)
  · apply Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
    intro v _
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖infiniteProjection F v x.val‖ ≤ (r : ℝ) * AdelicMatrixHeight.infiniteLocal F r g v
    rw [hx]
    exact (entry_le_localMaximum (infiniteProjection F v) g i j).trans
      (le_mul_of_one_le_left (localMaximum_nonneg _ _) (by exact_mod_cast hr))
  · have hfin : (fun v : FinitePlace F => ‖x.val.2 v‖).HasFiniteMulSupport :=
      NumberField.FiniteAdeleRing.hasFiniteMulSupport_norm (ideleProductEquiv F x).2
    apply finprod_le_finprod₀ hfin (fun _ => norm_nonneg _)
      (AdelicMatrixHeight.hasFiniteMulSupport_finiteLocal F r hr g)
    intro v
    change ‖finiteProjection F v x.val‖ ≤ AdelicMatrixHeight.finiteLocal F r g v
    rw [hx]
    exact entry_le_localMaximum (finiteProjection F v) g i j

private theorem upperTriangularNorm_le_height (hr : 0 < r) (b : B) (j : Fin r) :
    valℝ (upperTriangularNorm F r j b) ≤ H b.val :=
  ideleNorm_le_matrixHeight_of_entry F r hr b.val j j (upperTriangularDiagonal F r b j) rfl

private theorem inv_upperTriangularNorm_le_height (hr : 0 < r) (b : B) (j : Fin r) :
    (valℝ (upperTriangularNorm F r j b))⁻¹ ≤ H b.val := by
  rw [← NNReal.coe_inv, ← Units.val_inv_eq_inv_val, ← map_inv, ← AdelicMatrixHeight.height_inv]
  exact upperTriangularNorm_le_height F r hr b⁻¹ j

private theorem upperTriangularWeight_le_height_pow (hr : 0 < r) (b : B) (s : Fin r → ℝ)
    (d : ℕ) (hd : (∑ j, |s j|) ≤ d) :
    (∏ j, (valℝ (upperTriangularNorm F r j b)) ^ s j) ≤ H b.val ^ d := by
  have hbase (j : Fin r) : (valℝ (upperTriangularNorm F r j b)) ^ s j ≤ H b.val ^ |s j| := by
    have hp : (0 : ℝ) ≤ valℝ (upperTriangularNorm F r j b) := NNReal.coe_nonneg _
    by_cases hs : 0 ≤ s j
    · rw [abs_of_nonneg hs]
      exact Real.rpow_le_rpow hp (upperTriangularNorm_le_height F r hr b j) hs
    · have h := (not_le.mp hs).le
      rw [abs_of_nonpos h, show s j = -(-s j) by ring, Real.rpow_neg_eq_inv_rpow, neg_neg]
      exact Real.rpow_le_rpow (inv_nonneg.mpr hp) (inv_upperTriangularNorm_le_height F r hr b j)
        (neg_nonneg.mpr h)
  calc
    _ ≤ ∏ j, H b.val ^ |s j| := Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (by positivity) _)
      (fun j _ => hbase j)
    _ = H b.val ^ (∑ j, |s j|) := by
      rw [Real.rpow_sum_of_pos (zero_lt_one.trans_le (one_le_height F r hr b.val))]
    _ ≤ H b.val ^ d := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_height F r hr b.val) hd

/-- A fixed power of the matrix height controls all right translates of the
spherical Iwasawa weight, relative to the weight at the original point. -/
def AdelicIwasawaWeightRightHeightStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (r : ℕ) (s : Fin r → ℝ),
    ∃ d : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ g h : AdelicGL F r,
      iwasawaWeight F r s (g * h) ≤ M * iwasawaWeight F r s g * AdelicMatrixHeight.height F r h ^ d

theorem exists_iwasawaWeight_mul_le_height_pow (s : Fin r → ℝ) :
    ∃ d : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ g h : AdelicGL F r,
      iwasawaWeight F r s (g * h) ≤ M * iwasawaWeight F r s g * H h ^ d := by
  by_cases hr : 0 < r
  · obtain ⟨d, hd⟩ := exists_nat_ge (∑ j, |s j|)
    obtain ⟨C, hC⟩ := ((isCompact_standardCompact F r).image
      (AdelicMatrixHeight.continuous_height F hr)).bddAbove
    let C₀ := max 1 C
    have hC₀ : 0 < C₀ := zero_lt_one.trans_le (le_max_left _ _)
    have hK (k : standardCompact F r) : H (k : AdelicGL F r) ≤ C₀ :=
      (hC ⟨k, k.property, rfl⟩).trans (le_max_right _ _)
    have hglobal (y : AdelicGL F r) : iwasawaWeight F r s y ≤ C₀ ^ d * H y ^ d := by
      obtain ⟨b, k, hy, hb, hk⟩ := exists_isStandardIwasawaFactorization F r y
      let b' : B := ⟨b, hb⟩
      let k' : standardCompact F r := ⟨k, hk⟩
      have hby : H b ≤ H y * C₀ := calc
        _ = H (y * k⁻¹) := by rw [hy, mul_inv_cancel_right]
        _ ≤ H y * H k⁻¹ := height_mul_le F r hr y k⁻¹
        _ ≤ _ := by
          rw [AdelicMatrixHeight.height_inv]
          exact mul_le_mul_of_nonneg_left (hK k') (zero_le_one.trans (one_le_height F r hr y))
      change y = (b' : AdelicGL F r) * (k' : AdelicGL F r) at hy
      conv_lhs => rw [hy, iwasawaWeight_borel_mul_compact]
      calc
        _ ≤ H b ^ d := upperTriangularWeight_le_height_pow F r hr b' s d hd
        _ ≤ (H y * C₀) ^ d := pow_le_pow_left₀ (zero_le_one.trans (one_le_height F r hr b)) hby _
        _ = _ := by rw [mul_pow, mul_comm]
    refine ⟨d, C₀ ^ d * C₀ ^ d, by positivity, ?_⟩
    intro g h
    obtain ⟨b, k, hg, hb, hk⟩ := exists_isStandardIwasawaFactorization F r g
    let b' : B := ⟨b, hb⟩
    let k' : standardCompact F r := ⟨k, hk⟩
    have hkh : H (k * h) ≤ C₀ * H h := (height_mul_le F r hr k h).trans
      (mul_le_mul_of_nonneg_right (hK k') (zero_le_one.trans (one_le_height F r hr h)))
    have hfact : iwasawaWeight F r s (g * h) =
        iwasawaWeight F r s g * iwasawaWeight F r s (k * h) := by
      change g = (b' : AdelicGL F r) * (k' : AdelicGL F r) at hg
      rw [hg, mul_assoc, iwasawaWeight_mul_left, iwasawaWeight_borel_mul_compact]
    rw [hfact]
    calc
      _ ≤ iwasawaWeight F r s g * (C₀ ^ d * H (k * h) ^ d) :=
        mul_le_mul_of_nonneg_left (hglobal (k * h)) (iwasawaWeight_pos F r s g).le
      _ ≤ iwasawaWeight F r s g * (C₀ ^ d * (C₀ * H h) ^ d) := by
        have hpow := pow_le_pow_left₀ (zero_le_one.trans (one_le_height F r hr (k * h))) hkh d
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (pow_nonneg hC₀.le d))
          (iwasawaWeight_pos F r s g).le
      _ = _ := by rw [mul_pow]; ring
  · obtain rfl : r = 0 := Nat.eq_zero_of_not_pos hr
    exact ⟨0, 1, zero_lt_one, fun g h => by simp [iwasawaWeight]⟩

theorem adelicIwasawaWeightRightHeight : AdelicIwasawaWeightRightHeightStatement.{u} :=
  fun F _ _ r s => exists_iwasawaWeight_mul_le_height_pow F r s

end Langlands.Global.PrimitiveAdelicHeight
