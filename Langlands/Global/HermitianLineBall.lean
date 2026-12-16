import Langlands.Global.HermitianLineExponential
import Langlands.Global.SimilitudeTraceNondegenerate
import Langlands.Geometry.Manifold.LinearLieGroup.NormalizedExponentialDensity

/-! # Normalized real Haar volume in line coordinates -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.LinearLieGroup Filter Metric MeasureTheory Module Set
open scoped TensorProduct _root_.Topology ENNReal NNReal

namespace Langlands.Global.WeilSiegel.IsFrameLineTwist
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] {σ : AlgebraInvolution ℚ B}
local notation "A" => ℝ ⊗[ℚ] B
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : CompleteSpace A := FiniteDimensional.complete ℝ _
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
variable {a : rationalLevels σ} {ρ : AlgebraInvolution ℚ B}
    (ht : IsFrameLineTwist σ a ρ) (h : IsUnit (realLevel σ a))
    {n : ℕ} (β : Basis (Fin n) ℝ σ.realSkew)
local notation "L" => frameLineGroup (σ.baseChange ℝ) (realLevel σ a)
local notation "u" => ht.lineExp h β.equivFun.symm

/-- Coordinates on the twisted Lie algebra induced by the original skew basis. -/
def lineBasis : Basis (Fin n) ℝ ρ.realSkew := β.map (ht.skewEquiv h)

section
variable [Nontrivial B]

theorem lineExp_image (r : ℝ) :
    u '' ball 0 r = (ht.lie h).exponentialBox (ht.lineBasis h β) r := rfl

/-- Convert exponential density in the transported basis from side length to radius. -/
theorem lineExp_volume {μ : Measure L} [IsLocallyFiniteMeasure μ]
    {T : LinearMap.BilinForm ℝ ρ.realSkew} {c : ℝ}
    (hμ : (ht.lie h).HasExponentialDensity μ T c) :
    HasBallImageVolume u μ n (2 ^ n * (c * Real.sqrt |(T.toMatrix (ht.lineBasis h β)).det|)) := by
  constructor
  · obtain ⟨s,hs,hs'⟩ := μ.finiteAt_nhds 1
    rw [← ht.lineExp_nhds h β.equivFun.symm] at hs
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (mem_map.mp hs)
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    exact (lt_of_le_of_lt (measure_mono (image_subset_iff.mpr
      ((ball_subset_ball hr.2.le).trans hsub))) hs').ne
  · have hlim := IsExpLieAlgebra.HasExponentialDensity.tendsto_basis
      (ht.lie h) hμ (ht.lineBasis h β)
    apply (tendsto_const_nhds.mul hlim).congr'
    filter_upwards with r
    rw [ht.lineExp_image h β,mul_pow,div_mul_eq_div_div,← mul_div_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]

end

variable [IsSimpleRing B]

/-- Normalize by the reciprocal square root of the absolute Gram determinant in
line coordinates. In this normalization the leading coefficient is `2 ^ n`. -/
theorem exists_lineHaar :
    ∃ μ : Measure L, μ.IsHaarMeasure ∧
      (ht.lie h).HasExponentialDensity μ ρ.realSkewTraceForm
        (Real.sqrt |(ρ.realSkewTraceForm.toMatrix (ht.lineBasis h β)).det|)⁻¹ ∧
      HasBallImageVolume u μ n (2 ^ n) := by
  let v := Real.sqrt |(ρ.realSkewTraceForm.toMatrix (ht.lineBasis h β)).det|
  have hv : 0 < v := Real.sqrt_pos.2 (abs_pos.2
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (ht.lineBasis h β)).mp
      ρ.realSkewTraceForm_nondegenerate))
  obtain ⟨μ,hμ,hT⟩ := (ht.lie h).exists_normalizedExponentialHaar
    ρ.realSkewTraceForm ρ.realSkewTraceForm_nondegenerate
  let k : ℝ≥0 := ⟨v⁻¹,(inv_pos.mpr hv).le⟩
  have hk : k ≠ 0 := NNReal.coe_ne_zero.mp (inv_ne_zero hv.ne')
  have hν : (k • μ).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul μ hk
  have hD : (ht.lie h).HasExponentialDensity (k • μ) ρ.realSkewTraceForm v⁻¹ := by
    have hres := hT.nnreal_smul k
    rw [mul_one] at hres
    exact hres
  refine ⟨k • μ,hν,hD,?_⟩
  let : LocallyCompactSpace L := (ht.lie h).locallyCompactSpace
  have hvol := ht.lineExp_volume h β hD
  change HasBallImageVolume u (k • μ) n (2 ^ n * (v⁻¹ * v)) at hvol
  simpa only [inv_mul_cancel₀ hv.ne',mul_one] using hvol

end Langlands.Global.WeilSiegel.IsFrameLineTwist
