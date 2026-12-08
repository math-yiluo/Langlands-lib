import Langlands.Global.GeneralLinearAdjacentSwapRestrictionGeometry
import Langlands.Automorphic.RealPlaceParameterNormPowerTwist
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The half-modulus on an adjacent pair of Levi blocks -/

noncomputable section

universe u

open NumberField
open scoped Classical BigOperators NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearIntertwiningLevi

open GeneralLinear (BlockShape)
open AdelicBlockParabolic AdelicBlockDeterminantCharacter
open Automorphic.RealPlaceNormPowerTwist (normPower_adelicDeterminant)

private def blockModulusExponent {N : ℕ} (B : BlockShape N) (i : Fin B.length) : ℤ :=
  (∑ a ∈ Finset.univ.filter (fun a => i < a), (B.size a : ℤ)) -
    ∑ a ∈ Finset.univ.filter (fun a => a < i), (B.size a : ℤ)

variable {N : ℕ} (B : BlockShape N) (j : ℕ) (h : j + 1 < B.length)

/-- The excess in the modulus exponent on either block of an adjacent pair
is the total size after the pair minus the total size before it. -/
def adjacentSwapOuterModulusExponent : ℤ :=
  (∑ a ∈ Finset.univ.filter (fun a : Fin B.length => j + 1 < a.val), (B.size a : ℤ)) -
    ∑ a ∈ Finset.univ.filter (fun a : Fin B.length => a.val < j), (B.size a : ℤ)

/-- The exponent of the determinant twist that compensates for the outer
blocks in the normalized adjacent-swap restriction. -/
def adjacentSwapRestrictionExponent : ℂ :=
  -(adjacentSwapOuterModulusExponent B j : ℂ) / 2

local notation "i₀" => (Fin.mk j (Nat.lt_of_succ_lt h) : Fin B.length)
local notation "i₁" => (Fin.mk (j + 1) h : Fin B.length)
local notation "R" => adjacentSwapSourceShape B j h

private theorem blockModulusExponent_adjacent_zero :
    blockModulusExponent B i₀ = adjacentSwapOuterModulusExponent B j + B.size i₁ := by
  have he : Finset.univ.filter (fun a : Fin B.length => i₀ < a) =
      insert i₁ (Finset.univ.filter (fun a : Fin B.length => j + 1 < a.val)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  have hi : i₁ ∉ Finset.univ.filter (fun a : Fin B.length => j + 1 < a.val) := by simp
  unfold blockModulusExponent adjacentSwapOuterModulusExponent
  rw [he, Finset.sum_insert hi]
  simp only [Fin.lt_def]
  ring

private theorem blockModulusExponent_adjacent_one :
    blockModulusExponent B i₁ = adjacentSwapOuterModulusExponent B j - B.size i₀ := by
  have he : Finset.univ.filter (fun a : Fin B.length => a < i₁) =
      insert i₀ (Finset.univ.filter (fun a : Fin B.length => a.val < j)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  have hi : i₀ ∉ Finset.univ.filter (fun a : Fin B.length => a.val < j) := by simp
  unfold blockModulusExponent adjacentSwapOuterModulusExponent
  rw [he, Finset.sum_insert hi]
  change _ - ((B.size i₀ : ℤ) + _) = _ - _ - _
  simp only [Fin.lt_def]
  ring

private def logUnit (a : ℝ≥0ˣ) : ℝ :=
  Real.log ((a : ℝ≥0) : ℝ)

private theorem coe_unit_pos (a : ℝ≥0ˣ) : 0 < ((a : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr a.ne_zero)

private theorem logUnit_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0ˣ) :
    logUnit (∏ i ∈ s, a i) = ∑ i ∈ s, logUnit (a i) := by
  simp only [logUnit, Units.coe_prod, NNReal.coe_prod]
  exact Real.log_prod fun i _ => (coe_unit_pos (a i)).ne'

private theorem logUnit_div_pow (a b : ℝ≥0ˣ) (p q : ℕ) :
    logUnit (a ^ p / b ^ q) = p * logUnit a - q * logUnit b := by
  simp only [logUnit, Units.val_div_eq_div_val, NNReal.coe_div, Units.val_pow_eq_pow_val,
    NNReal.coe_pow]
  rw [Real.log_div (pow_ne_zero _ (coe_unit_pos a).ne')
    (pow_ne_zero _ (coe_unit_pos b).ne'), Real.log_pow, Real.log_pow]

variable {F : Type u} [Field F] [NumberField F]

private theorem logUnit_leviCharacter {d : ℕ} (E : BlockShape d) (z : FullLevi F E) :
    logUnit (leviCharacter F E z) = ∑ i : Fin E.length,
      (blockModulusExponent E i : ℝ) * logUnit (determinantNorm F (E.size i) (z i)) := by
  let l (i : Fin E.length) := logUnit (determinantNorm F (E.size i) (z i))
  have hswap :
      (∑ i : Fin E.length, ∑ a ∈ Finset.univ.filter (fun a => i < a), (E.size i : ℝ) * l a) =
      ∑ a : Fin E.length, ∑ i ∈ Finset.univ.filter (fun i => i < a), (E.size i : ℝ) * l a := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  simp only [leviCharacter_apply, logUnit_prod, logUnit_div_pow, Finset.sum_sub_distrib]
  change (∑ i, ∑ a ∈ Finset.univ.filter (fun a => i < a), (E.size a : ℝ) * l i) -
    (∑ i, ∑ a ∈ Finset.univ.filter (fun a => i < a), (E.size i : ℝ) * l a) = _
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul]
  simp [blockModulusExponent, l]

private theorem logUnit_leviCharacter_adjacentSwapLeviPair (z : FullLevi F R) :
    logUnit (leviCharacter F B (adjacentSwapLeviPair B j h z)) =
      logUnit (leviCharacter F R z) + (adjacentSwapOuterModulusExponent B j : ℝ) *
        (logUnit (determinantNorm F (B.size i₀) (z (0 : Fin 2))) +
          logUnit (determinantNorm F (B.size i₁) (z (1 : Fin 2)))) := by
  have hne : i₀ ≠ i₁ := fun he => Nat.ne_of_lt (Nat.lt_succ_self j) (congrArg Fin.val he)
  let f (i : Fin B.length) := (blockModulusExponent B i : ℝ) *
    logUnit (determinantNorm F (B.size i) (adjacentSwapLeviPair B j h z i))
  have hf : (∑ i : Fin B.length, f i) = f i₀ + f i₁ := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin B.length)))]
    · exact Finset.sum_pair hne
    · intro i _ hi
      have h0 : i.val ≠ j := by
        intro he
        have e : i = i₀ := Fin.ext he
        rw [e] at hi
        exact hi (Finset.mem_insert_self _ _)
      have h1 : i.val ≠ j + 1 := by
        intro he
        have e : i = i₁ := Fin.ext he
        rw [e] at hi
        exact hi (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp [f, adjacentSwapLeviPair_of_ne B j h z i h0 h1, logUnit]
  have hsize₀ : blockModulusExponent R (0 : Fin 2) = B.size i₁ := by
    simp [blockModulusExponent, Finset.sum_filter, Fin.sum_univ_two, adjacentSwapSourceShape]
  have hsize₁ : blockModulusExponent R (1 : Fin 2) = -(B.size i₀ : ℤ) := by
    simp [blockModulusExponent, Finset.sum_filter, Fin.sum_univ_two, adjacentSwapSourceShape]
  rw [logUnit_leviCharacter B, hf, logUnit_leviCharacter R]
  change f i₀ + f i₁ = (∑ i : Fin 2, (blockModulusExponent R i : ℝ) *
    logUnit (determinantNorm F ((R).size i) (z i))) + _
  rw [Fin.sum_univ_two, hsize₀, hsize₁]
  simp only [f, adjacentSwapLeviPair_zero, adjacentSwapLeviPair_one]
  rw [blockModulusExponent_adjacent_zero B j h, blockModulusExponent_adjacent_one B j h]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_neg]
  change
    ((_ : ℝ) + _) * logUnit (determinantNorm F (B.size i₀) (z (0 : Fin 2))) +
      ((_ : ℝ) - _) * logUnit (determinantNorm F (B.size i₁) (z (1 : Fin 2))) =
      (_ : ℝ) * logUnit (determinantNorm F (B.size i₀) (z (0 : Fin 2))) +
      (_ : ℝ) * logUnit (determinantNorm F (B.size i₁) (z (1 : Fin 2))) + _
  ring

private theorem logUnit_determinantNorm_leviEmbedding {d : ℕ} (E : BlockShape d)
    (z : FullLevi F E) :
    logUnit (determinantNorm F d (E.leviEmbedding (Adeles F) z)) =
      ∑ i, logUnit (determinantNorm F (E.size i) (z i)) := by
  change logUnit (IdeleAbsoluteValue.full F
    (GeneralLinear.determinant (E.leviInParabolic (Adeles F) z).val)) = _
  rw [GeneralLinear.determinant_blockParabolic E, E.leviProjection_section, map_prod, logUnit_prod]
  rfl

private theorem coe_leviHalfCharacter_eq_exp {d : ℕ} (E : BlockShape d) (z : FullLevi F E) :
    (leviHalfCharacter F E z : ℂ) =
      Complex.exp ((logUnit (leviCharacter F E z) : ℂ) / 2) := by
  rw [coe_leviHalfCharacter, Real.coe_sqrt, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (coe_unit_pos (leviCharacter F E z)), Complex.ofReal_exp]
  unfold logUnit
  push_cast
  ring_nf

/-- The determinant norm power of the restriction cancels the quotient of
the ambient and the two-block half-moduli on the inserted Levi point. -/
theorem inv_leviHalfCharacter_mul_adjacentSwapRestrictionExponent (z : FullLevi F R) :
    (leviHalfCharacter F R z : ℂ)⁻¹ *
      ((HeckeCharacter.normPower F (adjacentSwapRestrictionExponent B j)).adelicDeterminant _
        ((R).leviEmbedding (Adeles F) z) : ℂ) =
      (leviHalfCharacter F B (adjacentSwapLeviPair B j h z) : ℂ)⁻¹ := by
  simp only [coe_leviHalfCharacter_eq_exp, normPower_adelicDeterminant, ← Complex.exp_neg,
    ← Complex.exp_add]
  apply congrArg Complex.exp
  change -((logUnit (leviCharacter F R z) : ℂ) / 2) +
    adjacentSwapRestrictionExponent B j *
      (logUnit (determinantNorm F _ ((R).leviEmbedding (Adeles F) z)) : ℂ) =
      -((logUnit (leviCharacter F B (adjacentSwapLeviPair B j h z)) : ℂ) / 2)
  rw [logUnit_leviCharacter_adjacentSwapLeviPair, logUnit_determinantNorm_leviEmbedding]
  change _ + adjacentSwapRestrictionExponent B j *
    ((∑ i : Fin 2, logUnit (determinantNorm F ((R).size i) (z i))) : ℝ) = _
  rw [Fin.sum_univ_two]
  change _ + adjacentSwapRestrictionExponent B j *
    ((logUnit (determinantNorm F (B.size i₀) (z (0 : Fin 2))) +
      logUnit (determinantNorm F (B.size i₁) (z (1 : Fin 2)))) : ℝ) = _
  unfold adjacentSwapRestrictionExponent
  push_cast
  ring

end Langlands.Global.GeneralLinearIntertwiningLevi
