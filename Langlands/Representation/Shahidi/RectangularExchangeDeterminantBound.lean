import Langlands.Representation.Shahidi.RectangularExchangeWeakIntegral
import Langlands.Representation.Shahidi.SupercuspidalWhittakerScalarCover
import Langlands.Representation.RankinSelberg.TwoBlockDeformationCell

/-! # Bounding the determinant in the rectangular exchange -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet RankinSelberg Whittaker
open scoped NNReal

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance glTopologicalGroup (k : ℕ) :
    IsTopologicalGroup (GeneralLinear k F.Carrier) := (T).generalLinearTopologicalGroup k

variable (m d : ℕ)

local notation "r" => (m + 1)
local notation "c" => (d + 1)
local notation "n" => (d + 1 + m)
local notation "bRank" => (d + 1 + (m + 1))
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "Gb" => GeneralLinear (d + 1 + (m + 1)) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin (d + 1)) F.Carrier
local notation "w₀" => blockWeyl c r F.Carrier
set_option quotPrecheck false in
local notation "j₀" => (blockWeylPermutation c r).symm (0 : Fin bRank)

private theorem continuous_bigVal : Continuous (fun g : Gb => g.val) := Units.continuous_val

/-- The first column of the inverse second-block argument, written in the
original target rectangular coordinates. -/
def rectangularExchangeInverseFirstColumn (X : XMat) : Fin bRank → F.Carrier :=
  fun j => (w₀⁻¹ * lower c r F.Carrier (-X)) j 0

theorem continuous_rectangularExchangeInverseFirstColumn :
    Continuous (rectangularExchangeInverseFirstColumn F m d) := by
  apply continuous_pi
  intro j
  have h : Continuous (fun X : XMat => w₀⁻¹ * lower c r F.Carrier (-X)) :=
    continuous_const.mul ((continuous_lower c r F.Carrier).comp continuous_neg)
  exact (continuous_apply (0 : Fin bRank)).comp
    ((continuous_apply j).comp ((continuous_bigVal F m d).comp h))

private theorem inverseFirstColumn_selected (X : XMat) :
    rectangularExchangeInverseFirstColumn F m d X j₀ = 1 := by
  unfold rectangularExchangeInverseFirstColumn
  rw [blockWeyl, permutation_inv, permutation_mul_entry]
  change lower c r F.Carrier (-X) ((blockWeylPermutation c r) j₀) 0 = 1
  rw [Equiv.apply_symm_apply]
  change lower c r F.Carrier (-X) ((0 : Fin c).castAdd r) ((0 : Fin c).castAdd r) = 1
  rw [lower_first_first, ite_eq_left rfl]

private theorem inverseFirstColumn_actual (X : XMat) (g : G) (j : Fin bRank) :
    (rectangularExchangeSecondArgument F m d g X)⁻¹ j 0 =
      rectangularExchangeInverseFirstColumn F m d X j := by
  rw [rectangularExchangeSecondArgument, mul_inv_rev, mul_inv_rev, OpenCell.lower_inv, ← map_inv blockSum]
  change (w₀⁻¹ * (lower c r F.Carrier (-X) * blockSum ((1 : GeneralLinear c F.Carrier)⁻¹, g⁻¹))) j 0 = _
  rw [inv_one, ← mul_assoc]
  change (w₀⁻¹ * lower c r F.Carrier (-X) * blockSum ((1 : GeneralLinear c F.Carrier), g⁻¹)) j
    ((0 : Fin c).castAdd r) = (w₀⁻¹ * lower c r F.Carrier (-X)) j ((0 : Fin c).castAdd r)
  rw [OpenCell.mul_apply_split]
  simp [OpenCell.one_apply_gl, mul_ite, -Fin.natAdd_eq_addNat]

private theorem mul_unipotent_firstColumn (h : Gb) (u : upperUnipotent bRank F.Carrier) (j : Fin bRank) :
    (h * u.val) j 0 = h j 0 := by
  change (h.val * u.val.val) j 0 = _
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp
  · intro l _ hl
    rw [UpperUnipotent.entry_eq_zero u (Fin.pos_iff_ne_zero.mpr hl), mul_zero]
  · simp

private theorem inverseFirstColumn_scalar (X : XMat) (g : G)
    (u : upperUnipotent bRank F.Carrier) (z : F.Carrierˣ) (k : Gb)
    (h : rectangularExchangeSecondArgument F m d g X = u.val * (scalar z * k)) (j : Fin bRank) :
    rectangularExchangeInverseFirstColumn F m d X j = (z⁻¹ : F.Carrierˣ).val * (k⁻¹) j 0 := by
  have hgrp : (rectangularExchangeSecondArgument F m d g X)⁻¹ * u.val = k⁻¹ * scalar z⁻¹ := by
    rw [h, mul_inv_rev, inv_mul_cancel_right, mul_inv_rev, ← map_inv scalar]
  have he := congrArg (fun M : Gb => M j (0 : Fin bRank)) hgrp
  rw [mul_unipotent_firstColumn F m d, inverseFirstColumn_actual F m d] at he
  rw [he]
  change ((k⁻¹).val * Matrix.diagonal (fun _ : Fin bRank => (z⁻¹ : F.Carrierˣ).val)) j 0 = _
  rw [Matrix.mul_diagonal, mul_comm]

/-- Both a scalar in the upper-unipotent compact cover and its inverse are
recovered from the compact representative and the fixed inverse column. -/
theorem rectangularExchange_scalar_coordinates (X : XMat) (g : G)
    (u : upperUnipotent bRank F.Carrier) (z : F.Carrierˣ) (k : Gb)
    (h : rectangularExchangeSecondArgument F m d g X = u.val * (scalar z * k)) :
    (z : F.Carrier) = (k⁻¹) j₀ 0 ∧
      (z⁻¹ : F.Carrierˣ).val = ∑ j : Fin bRank, k 0 j * rectangularExchangeInverseFirstColumn F m d X j := by
  have hV := inverseFirstColumn_scalar F m d X g u z k h
  constructor
  · have he := hV j₀
    rw [inverseFirstColumn_selected] at he
    calc
      (z : F.Carrier) = (z : F.Carrier) * 1 := (mul_one _).symm
      _ = (z : F.Carrier) * ((z⁻¹ : F.Carrierˣ).val * (k⁻¹) j₀ 0) := by rw [← he]
      _ = (k⁻¹) j₀ 0 := by rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  · simp_rw [hV, mul_left_comm _ (z⁻¹ : F.Carrierˣ).val]
    rw [← Finset.mul_sum]
    change (z⁻¹ : F.Carrierˣ).val = (z⁻¹ : F.Carrierˣ).val * (k * k⁻¹) 0 0
    rw [mul_inv_cancel, OpenCell.one_apply_gl, ite_eq_left rfl, mul_one]

private theorem determinantNorm_secondArgument (g : G) (X : XMat) :
    (T).determinantNorm bRank (rectangularExchangeSecondArgument F m d g X) = (T).determinantNorm r g := by
  simpa only [rectangularExchangeSecond, Matrix.zero_mul, upper_zero, one_mul,
    rectangularExchangeSecondArgument] using rectangularExchangeSecond_determinantNorm F m d 0 g X

/-- On bounded target columns, any second Whittaker coefficient with a
compact unipotent and scalar cover bounds both the pivot determinant norm
and its reciprocal. -/
theorem rectangularExchange_determinantNorm_bounds (W : Gb → ℂ)
    (hW : HasWhittakerCompactScalarCover F n W)
    (C : Set XMat) (hC : IsCompact C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (X : XMat) (g : G), X ∈ C →
      W (rectangularExchangeSecondArgument F m d g X) ≠ 0 →
      (((T).determinantNorm r g : ℝ≥0) : ℝ) ≤ B ∧
        (((T).determinantNorm r g⁻¹ : ℝ≥0) : ℝ) ≤ B := by
  obtain ⟨K, hK, hs⟩ := hW
  let N (k : Gb) : ℝ := ((T).determinantNorm bRank k : ℝ≥0)
  have hN : Continuous N := NNReal.continuous_coe.comp
    (Units.continuous_val.comp ((T).determinantNormContinuous bRank).continuous)
  let U (k : Gb) := (T).normalizedAbs ((k⁻¹) j₀ 0) ^ bRank * N k
  have hU : Continuous U := (((T).continuous_normalizedAbs.comp ((continuous_apply (0 : Fin bRank)).comp
    ((continuous_apply j₀).comp ((continuous_bigVal F m d).comp continuous_inv)))).pow _).mul hN
  let L (a : Gb × XMat) := (T).normalizedAbs
    (∑ j : Fin bRank, a.1 0 j * rectangularExchangeInverseFirstColumn F m d a.2 j) ^ bRank * N a.1⁻¹
  have hsum : Continuous (fun a : Gb × XMat =>
      ∑ j : Fin bRank, a.1 0 j * rectangularExchangeInverseFirstColumn F m d a.2 j) := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply j).comp ((continuous_apply (0 : Fin bRank)).comp
      ((continuous_bigVal F m d).comp continuous_fst))).mul
        ((continuous_apply j).comp ((continuous_rectangularExchangeInverseFirstColumn F m d).comp continuous_snd))
  have hL : Continuous L := ((T).continuous_normalizedAbs.comp hsum |>.pow _).mul (hN.comp continuous_fst.inv)
  obtain ⟨B₁, hB₁⟩ := hK.bddAbove_image hU.continuousOn
  obtain ⟨B₂, hB₂⟩ := (hK.prod hC).bddAbove_image hL.continuousOn
  refine ⟨max 1 (max B₁ B₂), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro X g hX hg
  obtain ⟨u, z, k, hk, hD⟩ := hs _ hg
  have hu : (T).determinantNorm bRank u.val = 1 :=
    TwoBlockDeformation.determinantNorm_eq_one_of_mem_upperUnipotent F T u.property
  have hdet := determinantNorm_secondArgument F m d g X
  rw [hD, map_mul, map_mul, hu, one_mul] at hdet
  have hnorm := (congrArg (· * (T).determinantNorm bRank k)
    ((T).determinantNorm_scalar bRank z)).symm.trans hdet
  obtain ⟨hz, hzi⟩ := rectangularExchange_scalar_coordinates F m d X g u z k hD
  have hpos : (((T).determinantNorm r g : ℝ≥0) : ℝ) = U k := by
    rw [← hnorm]
    simp only [U, N, Units.val_mul, Units.val_pow_eq_pow_val, NNReal.coe_mul, NNReal.coe_pow,
      (T).normalizedAbsUnits_coe, hz]
  have hneg : (((T).determinantNorm r g⁻¹ : ℝ≥0) : ℝ) = L (k, X) := by
    rw [map_inv, ← hnorm, mul_inv, ← inv_pow, ← map_inv (T).normalizedAbsUnits,
      ← map_inv ((T).determinantNorm bRank)]
    simp only [L, N, Units.val_mul, Units.val_pow_eq_pow_val, NNReal.coe_mul, NNReal.coe_pow,
      (T).normalizedAbsUnits_coe, hzi]
  refine ⟨?_, ?_⟩
  · rw [hpos]
    exact (hB₁ ⟨k, hk, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [hneg]
    exact (hB₂ ⟨(k, X), ⟨hk, hX⟩, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

end Langlands.Shahidi
