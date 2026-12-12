import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.BaseChange.WeylDiscriminantTopology
import Langlands.Shimura.Unitary.HarrisBallCartan
import Langlands.Shimura.Unitary.HarrisBallHaar
import Langlands.Shimura.Unitary.HarrisRankTwoWeylDiscriminant
import Langlands.Shimura.Unitary.HarrisUnitaryDiagonalCircle

/-! # The rank-two Haar comparison for a weighted inverse Weyl discriminant -/

noncomputable section

open Matrix MeasureTheory Langlands.BaseChange Langlands.JacquetLanglands
open scoped ENNReal ComplexConjugate

set_option autoImplicit false

namespace Langlands.Shimura

local notation "A" => Matrix (Fin 2) (Fin 2) ℂ
local notation "GL₂" => GeneralLinear 2 ℂ

private def swapMatrix : A := !![0, 1; 1, 0]

private theorem swapMatrix_sq : swapMatrix * swapMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [swapMatrix, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply]

/-- The unit matrix that interchanges the positive and negative coordinate axes. -/
def harrisRankTwoSwap : GL₂ := ⟨swapMatrix, swapMatrix, swapMatrix_sq, swapMatrix_sq⟩

private theorem harrisRankTwoSwap_sq : harrisRankTwoSwap * harrisRankTwoSwap = 1 :=
  Units.ext swapMatrix_sq

/-- The squared Hilbert–Schmidt height in the two-dimensional matrix coordinates. -/
def harrisRankTwoHeight (x : GL₂) : ℝ := ∑ i, ∑ j, ‖x.val i j‖ ^ 2

/-- An arbitrary height weight divided by the square root of the absolute discriminant. -/
def harrisRankTwoWeylWeight (W : ℝ → ℝ≥0∞) (x : GL₂) : ℝ≥0∞ :=
  W (harrisRankTwoHeight x) / ENNReal.ofReal (Real.sqrt ‖weylDiscriminant x‖)

private local instance : MeasurableSpace GL₂ := borel GL₂
private local instance : BorelSpace GL₂ := ⟨rfl⟩

private theorem measurable_harrisRankTwoWeylWeight {W : ℝ → ℝ≥0∞} (hW : Measurable W) :
    Measurable (harrisRankTwoWeylWeight W) := by
  have hHeight : Continuous harrisRankTwoHeight := by
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (Units.continuous_val.matrix_elem i j).norm.pow 2
  exact (hW.comp hHeight.measurable).div (ENNReal.measurable_ofReal.comp
    (Real.continuous_sqrt.comp continuous_weylDiscriminant.norm).measurable)

variable {I : Type} [DecidableEq I] {d : I}

local notation "U" => HarrisUnitaryGroup 2 I d
local notation "K" => harrisUnitaryCompact 2 I d
local notation "B" => HarrisNegativeBall 1

variable (d) in
/-- Evaluation of an invertible matrix family at the distinguished real place. -/
def harrisRankTwoDistinguishedUnit : U →* GL₂ :=
  (Units.map (Pi.evalMonoidHom (fun _ : I => A) d)).comp
    (harrisArchimedeanInvolution 2 I d).unitary.subtype

local notation "M" => harrisRankTwoDistinguishedUnit d

private theorem continuous_harrisRankTwoDistinguishedUnit : Continuous M :=
  ((continuous_apply d).units_map (Pi.evalMonoidHom (fun _ : I => A) d)).comp
    continuous_subtype_val

private theorem rankTwoCompact_phases (k : K) :
    ∃ z : Fin 2 → ℂ, (M k.val).val = diagonal z ∧ ∀ i, ‖z i‖ = 1 := by
  let X := (M k.val).val
  have hc : X * signatureMatrix 2 1 = signatureMatrix 2 1 * X :=
    (mem_harrisUnitaryCompact_iff_commute (r := 1)).1 k.property
  have h₀₁ : X 0 1 = 0 := by
    have h := congrFun₂ hc 0 1
    norm_num [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    linear_combination -h / 2
  have h₁₀ : X 1 0 = 0 := by
    have h := congrFun₂ hc 1 0
    norm_num [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    linear_combination h / 2
  let z : Fin 2 → ℂ := fun i => X i i
  have hx : X = diagonal z := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply, z, h₀₁, h₁₀]
  have hu : X * star X = 1 := (mem_harrisUnitaryCompact_iff k.val).1 k.property d
  rw [hx] at hu
  refine ⟨z, hx, fun i => ?_⟩
  have h := congrFun₂ hu i i
  rw [Matrix.diagonal_mul, Matrix.star_apply] at h
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h
  apply (mul_self_inj_of_nonneg (norm_nonneg (z i)) zero_le_one).1
  simpa only [norm_mul, norm_star, norm_one, one_mul] using congrArg norm h

private theorem exists_rankTwoCompact_swap (k : K) :
    ∃ k' : K, M k'.val = harrisRankTwoSwap * M k.val * harrisRankTwoSwap := by
  obtain ⟨z, hz, hnorm⟩ := rankTwoCompact_phases k
  let z₀ : Circle := ⟨z 1, mem_sphere_zero_iff_norm.mpr (hnorm 1)⟩
  let z₁ : Circle := ⟨z 0, mem_sphere_zero_iff_norm.mpr (hnorm 0)⟩
  let c (i : Fin 2) (_ : I) (j : Fin 2) : ℤ := if j = i then 1 else 0
  let k₀ : K := harrisUnitaryCompactDiagonalCircle d (c 0) z₀
  let k₁ : K := harrisUnitaryCompactDiagonalCircle d (c 1) z₁
  refine ⟨k₀ * k₁, Units.ext ?_⟩
  change harrisUnitaryMatrix k₀.val d * harrisUnitaryMatrix k₁.val d =
    swapMatrix * (M k.val).val * swapMatrix
  have h (i : Fin 2) (w : Circle) :
      harrisUnitaryMatrix (harrisUnitaryCompactDiagonalCircle d (c i) w).val d =
        diagonal (fun j => ((w ^ c i d j : Circle) : ℂ)) :=
    harrisUnitaryCompactDiagonalCircle_apply_matrix d (c i) w d
  change harrisUnitaryMatrix (harrisUnitaryCompactDiagonalCircle d (c 0) z₀).val d *
    harrisUnitaryMatrix (harrisUnitaryCompactDiagonalCircle d (c 1) z₁).val d = _
  rw [h, h, Matrix.diagonal_mul_diagonal, hz]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [c, swapMatrix, Circle.coe_zpow,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.vecMul_diagonal] <;> rfl

private theorem rankTwoWeight_rotate (W : ℝ → ℝ≥0∞) (k : K) (x : GL₂) :
    harrisRankTwoWeylWeight W (M k.val * x) = harrisRankTwoWeylWeight W (x * M k.val) := by
  obtain ⟨z, hz, hnorm⟩ := rankTwoCompact_phases k
  have hDisc : weylDiscriminant (M k.val * x) = weylDiscriminant (x * M k.val) := by
    have h := weylDiscriminant_conj (M k.val) (x * M k.val)
    rwa [mul_assoc, mul_inv_cancel_right] at h
  have hleft : harrisRankTwoHeight (M k.val * x) = harrisRankTwoHeight x := by
    simp only [harrisRankTwoHeight, Units.val_mul, hz, Matrix.diagonal_mul, norm_mul,
      hnorm, one_mul]
  have hright : harrisRankTwoHeight (x * M k.val) = harrisRankTwoHeight x := by
    simp only [harrisRankTwoHeight, Units.val_mul, hz, Matrix.mul_diagonal, norm_mul,
      hnorm, mul_one]
  simp only [harrisRankTwoWeylWeight, hleft, hright, hDisc]

variable [Fintype I]

private theorem rankTwoBoost_weight_swap (W : ℝ → ℝ≥0∞) (t : ℝ) (k : K) :
    harrisRankTwoWeylWeight W (harrisRankTwoSwap * (M (harrisBallBoost I d 0 t) * M k.val)) ≤
      harrisRankTwoWeylWeight W (M (harrisBallBoost I d 0 t) * M k.val) := by
  obtain ⟨z, hz, hnorm⟩ := rankTwoCompact_phases k
  let a := M (harrisBallBoost I d 0 t)
  let x := a * M k.val
  let y := harrisRankTwoSwap * x
  have ha : a.val = !![(Real.cosh t : ℂ), (Real.sinh t : ℂ);
      (Real.sinh t : ℂ), (Real.cosh t : ℂ)] := by
    change harrisUnitaryMatrix (harrisBallBoost I d 0 t) d = _
    rw [harrisBallBoost_matrix_distinguished]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Fin.last, Matrix.diagonal_apply, Matrix.single_apply]
  have hx : x.val = !![(Real.cosh t : ℂ) * z 0, (Real.sinh t : ℂ) * z 1;
      (Real.sinh t : ℂ) * z 0, (Real.cosh t : ℂ) * z 1] := by
    change a.val * (M k.val).val = _
    rw [ha, hz]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_diagonal]
  have hy : y.val = !![(Real.sinh t : ℂ) * z 0, (Real.cosh t : ℂ) * z 1;
      (Real.cosh t : ℂ) * z 0, (Real.sinh t : ℂ) * z 1] := by
    change swapMatrix * x.val = _
    rw [hx]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [swapMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨hd, hh⟩ := harrisRankTwoWeylDiscriminant t (z 0) (z 1) x y (hnorm 0) (hnorm 1) hx hy
  change harrisRankTwoWeylWeight W y ≤ harrisRankTwoWeylWeight W x
  change harrisRankTwoHeight x = harrisRankTwoHeight y at hh
  rw [harrisRankTwoWeylWeight, harrisRankTwoWeylWeight, ← hh]
  exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hd)) _

variable [MeasurableSpace (HarrisUnitaryGroup 2 I d)]

variable (d) in
/-- On rank-two Harris unitary matrices, the Haar average of the weighted inverse
square root of the discriminant cannot increase after left multiplication by the swap. -/
def HarrisRankTwoWeylHaarComparisonStatement [BorelSpace (HarrisUnitaryGroup 2 I d)] : Prop :=
  have := ‹Fintype I›;
  ∀ (μ : Measure U), μ.IsHaarMeasure → ∀ (W : ℝ → ℝ≥0∞), Measurable W →
    (∫⁻ g : U, harrisRankTwoWeylWeight W (harrisRankTwoSwap * M g) ∂μ) ≤
      ∫⁻ g : U, harrisRankTwoWeylWeight W (M g) ∂μ

variable [BorelSpace (HarrisUnitaryGroup 2 I d)]

set_option maxHeartbeats 600000 in
theorem harrisRankTwoWeylHaarComparison : HarrisRankTwoWeylHaarComparisonStatement d := by
  intro μ hμ W hW
  let : μ.IsHaarMeasure := hμ
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : CompactSpace K := compactSpace_harrisUnitaryCompact 2 I d
  let η : Measure K := Measure.haar
  let : Measure.IsMulRightInvariant η :=
    Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace η
  let f := harrisRankTwoWeylWeight W
  have hf : Measurable f := measurable_harrisRankTwoWeylWeight hW
  have hrotate (k : K) (x : GL₂) : f (M k.val * x) = f (x * M k.val) :=
    rankTwoWeight_rotate W k x
  have hM : Measurable M := continuous_harrisRankTwoDistinguishedUnit.measurable
  obtain ⟨c, _, hc⟩ := exists_harrisBallHaar_lintegral (r := 1) μ η
  change (∫⁻ g : U, f (harrisRankTwoSwap * M g) ∂μ) ≤ ∫⁻ g : U, f (M g) ∂μ
  rw [hc (fun g => f (harrisRankTwoSwap * M g))
    (hf.comp ((measurable_const_mul harrisRankTwoSwap).comp hM)), hc (fun g => f (M g)) (hf.comp hM)]
  apply smul_le_smul_left
  apply lintegral_mono
  intro z
  obtain ⟨l, r, hz⟩ :=
    exists_harrisBallSection_eq_compact_mul_boost_mul_compact (I := I) (d := d) (r := 0) z
  obtain ⟨l', hl'⟩ := exists_rankTwoCompact_swap l
  let a := M (harrisBallBoost I d 0 (harrisBallRadius z))
  have hl : M l'.val * harrisRankTwoSwap = harrisRankTwoSwap * M l.val := by
    rw [hl', mul_assoc (_ * _), harrisRankTwoSwap_sq, mul_one]
  have havg (u : GL₂) (v : K) :
      (∫⁻ k : K, f (u * M ((r * k) * v).val) ∂η) = ∫⁻ k : K, f (u * M k.val) ∂η := by
    have hm : Measurable (fun k : K => f (u * M k.val)) :=
      hf.comp ((measurable_const_mul u).comp (hM.comp continuous_subtype_val.measurable))
    exact ((measurePreserving_mul_right η v).comp (measurePreserving_mul_left η r)).lintegral_comp hm
  calc
    (∫⁻ k : K, f (harrisRankTwoSwap * M (harrisBallSection I d z * k.val)) ∂η) =
        ∫⁻ k : K, f ((harrisRankTwoSwap * a) * M ((r * k) * l').val) ∂η := by
      refine lintegral_congr fun k => ?_
      have h : harrisRankTwoSwap * M (harrisBallSection I d z * k.val) =
          M l'.val * ((harrisRankTwoSwap * a) * M (r * k).val) := by
        simp only [hz, Subgroup.coe_mul, map_mul, ← mul_assoc, hl, a]
      rw [h, hrotate l']
      simp only [Subgroup.coe_mul, map_mul, mul_assoc]
    _ = ∫⁻ k : K, f ((harrisRankTwoSwap * a) * M k.val) ∂η := havg _ _
    _ ≤ ∫⁻ k : K, f (a * M k.val) ∂η :=
      lintegral_mono fun k => by simpa only [mul_assoc] using rankTwoBoost_weight_swap W _ k
    _ = ∫⁻ k : K, f (a * M ((r * k) * l).val) ∂η := (havg _ _).symm
    _ = ∫⁻ k : K, f (M (harrisBallSection I d z * k.val)) ∂η := by
      refine lintegral_congr fun k => ?_
      have h : M (harrisBallSection I d z * k.val) = M l.val * (a * M (r * k).val) := by
        simp only [hz, Subgroup.coe_mul, map_mul, mul_assoc, a]
      rw [h, hrotate l]
      simp only [Subgroup.coe_mul, map_mul, mul_assoc]

end Langlands.Shimura
