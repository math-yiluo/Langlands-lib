import Langlands.Analysis.RankOneNullCoordinates
import Langlands.HarmonicAnalysis.Distribution.ChartJacobianDensity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # The positive null coordinate chart -/

set_option autoImplicit false

noncomputable section

open Set Module
open scoped ContDiff

namespace Langlands.Analysis

local notation "V" => Fin 3 → ℝ
local notation "posU" => Set.ofPred (fun x : V => 0 < x 0)
local notation "π" => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)

private def nullChartForward (x : V) : V :=
  ![x 0, (x 1 - x 2 ^ 2) / x 0, x 2]

private def nullChartInverse (x : V) : V :=
  ![x 0, rankOneNullQuadratic (x 0) (x 1) (x 2), x 2]

private theorem contDiffOn_nullChartForward : ContDiffOn ℝ ∞ nullChartForward posU := by
  have hd (i : Fin 3) : ContDiffOn ℝ ∞ (fun x : V => x i) posU :=
    (π i).contDiff.contDiffOn
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact hd 0
  · exact ((hd 1).sub ((hd 2).pow 2)).div (hd 0) (fun x hx => (show 0 < x 0 from hx).ne')
  · exact hd 2

private theorem contDiff_nullChartInverse : ContDiff ℝ ∞ nullChartInverse := by
  have hd (i : Fin 3) : ContDiff ℝ ∞ (fun x : V => x i) := (π i).contDiff
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hd 0
  · exact ((hd 0).mul (hd 1)).add ((hd 2).pow 2)
  · exact hd 2

/-- Replace the quadratic coordinate `q` by `v = (q - y²)/u` on the open
subset where the positive root coordinate `u` is positive. -/
def rankOneNullChart : OpenPartialHomeomorph V V where
  toFun := nullChartForward
  invFun := nullChartInverse
  source := posU
  target := posU
  map_source' _ hx := hx
  map_target' _ hx := hx
  left_inv' x hx := by
    have hu : x 0 ≠ 0 := (show 0 < x 0 from hx).ne'
    funext j
    fin_cases j <;> simp [nullChartForward, nullChartInverse, rankOneNullQuadratic]
    field_simp
    ring
  right_inv' x hx := by
    have hu : x 0 ≠ 0 := (show 0 < x 0 from hx).ne'
    funext j
    fin_cases j <;> simp [nullChartForward, nullChartInverse, rankOneNullQuadratic]
    field_simp
  continuousOn_toFun := contDiffOn_nullChartForward.continuousOn
  continuousOn_invFun := contDiff_nullChartInverse.continuous.continuousOn
  open_source := isOpen_lt continuous_const (continuous_apply 0)
  open_target := isOpen_lt continuous_const (continuous_apply 0)

@[simp]
theorem mem_rankOneNullChart_source (x : V) : x ∈ rankOneNullChart.source ↔ 0 < x 0 := Iff.rfl

@[simp]
theorem mem_rankOneNullChart_target (x : V) : x ∈ rankOneNullChart.target ↔ 0 < x 0 := Iff.rfl

theorem rankOneNullChart_apply (x : V) : rankOneNullChart x = ![x 0, (x 1 - x 2 ^ 2) / x 0, x 2] := rfl

theorem rankOneNullChart_symm_apply (x : V) :
    rankOneNullChart.symm x = ![x 0, rankOneNullQuadratic (x 0) (x 1) (x 2), x 2] := rfl

theorem contDiffOn_rankOneNullChart : ContDiffOn ℝ ∞ rankOneNullChart rankOneNullChart.source :=
  contDiffOn_nullChartForward

theorem contDiff_rankOneNullChart_symm : ContDiff ℝ ∞ rankOneNullChart.symm :=
  contDiff_nullChartInverse

private def nullChartDerivative (x : V) : V →L[ℝ] V :=
  ContinuousLinearMap.pi
    ![π 0, (x 0)⁻¹ • (π 1 - (2 * x 2) • π 2) - ((x 1 - x 2 ^ 2) / x 0 ^ 2) • π 0, π 2]

private theorem hasFDerivAt_nullChart {x : V} (hu : x 0 ≠ 0) :
    HasFDerivAt rankOneNullChart (nullChartDerivative x) x := by
  apply hasFDerivAt_pi''
  intro j
  fin_cases j
  · exact hasFDerivAt_apply (𝕜 := ℝ) 0 x
  · have hinv := (hasFDerivAt_inv (𝕜 := ℝ) hu).comp x (hasFDerivAt_apply (𝕜 := ℝ) 0 x)
    have hd := ((hasFDerivAt_apply (𝕜 := ℝ) 1 x).sub
      ((hasFDerivAt_apply (𝕜 := ℝ) 2 x).pow 2)).mul hinv
    change HasFDerivAt (fun z : V => (z 1 - z 2 ^ 2) / z 0)
      ((π 1).comp (nullChartDerivative x)) x
    simp only [div_eq_mul_inv]
    refine hd.congr_fderiv ?_
    ext z
    simp [nullChartDerivative, div_eq_mul_inv, smul_eq_mul]
    ring
  · exact hasFDerivAt_apply (𝕜 := ℝ) 2 x

theorem fderiv_rankOneNullChart_apply {x : V} (hu : x 0 ≠ 0) (z : V) :
    fderiv ℝ rankOneNullChart x z = ![z 0,
      (x 0)⁻¹ * (z 1 - (2 * x 2) * z 2) - ((x 1 - x 2 ^ 2) / x 0 ^ 2) * z 0, z 2] := by
  rw [(hasFDerivAt_nullChart hu).fderiv]
  funext j
  fin_cases j <;> simp [nullChartDerivative]

/-- The chart's density in the coordinate basis is `1/u`. -/
theorem det_fderiv_rankOneNullChart {x : V} (hu : x 0 ≠ 0) :
    (fderiv ℝ rankOneNullChart x).det = (x 0)⁻¹ := by
  let b := Pi.basisFun ℝ (Fin 3)
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have hm (i j : Fin 3) :
      LinearMap.toMatrix b b (fderiv ℝ rankOneNullChart x).toLinearMap i j =
        fderiv ℝ rankOneNullChart x (b j) i := by
    simp [b]
  simp only [hm, fderiv_rankOneNullChart_apply hu]
  simp [b, Pi.basisFun_apply]

end Langlands.Analysis
