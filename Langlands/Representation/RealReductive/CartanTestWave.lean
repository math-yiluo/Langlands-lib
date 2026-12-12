import Langlands.Representation.RealReductive.CartanWavePropagation
import Langlands.Representation.RealReductive.InvariantTestL2
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! # Cartan wave propagation on smooth test functions -/

noncomputable section

open Filter Langlands.Analysis Langlands.Analysis.SumOfSquares Langlands.LinearLieGroup
  MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

private def cutoffTest {ε : ℝ} (hε : 0 < ε) (r t : ℝ) (f : R.smoothTestFunctions) :
    R.smoothTestFunctions :=
  ⟨B.waveCutoff ε r t • (f : G → ℂ), (B.contMDiff_waveCutoff hε r t).smul f.2.1,
    f.2.2.smul_left⟩

private theorem invariantTestDerivative_cutoffTest_apply {ε : ℝ} (hε : 0 < ε)
    (r t : ℝ) (i : B.SumOfSquaresIndex) (f : R.smoothTestFunctions) (g : G) :
    (R.invariantTestDerivative (B.sumOfSquaresDirection i) (B.cutoffTest hε r t f) : G → ℂ) g =
      B.boundedWaveCutoff hε r t g •
        (R.invariantTestDerivative (B.sumOfSquaresDirection i) f : G → ℂ) g +
      B.boundedWaveCutoffDerivative hε r t i g • (f : G → ℂ) g := by
  let Y := B.sumOfSquaresDirection i
  have hc := B.hasDerivAt_waveCutoff_mul_exp hε r t g Y
  have hc' := hc.congr_deriv ((B.boundedWaveCutoffDerivative_apply hε r t i g).trans hc.deriv).symm
  have hp := hc'.smul (R.hasDerivAt_mul_exp_invariantTestDerivative Y f g)
  have h := (R.hasDerivAt_mul_exp_invariantTestDerivative Y (B.cutoffTest hε r t f) g).deriv.symm.trans
    hp.deriv
  simpa only [zero_smul, R.exp_zero, mul_one, boundedWaveCutoff_apply] using h

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.Regular]
  [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant]

local notation "H" => Lp ℂ 2 μ
local notation "D" => LinearMap.range (R.smoothTestToL2 μ)
local notation "e" => R.smoothTestL2Equiv μ
local notation "M" => fun {ε : ℝ} (hε : 0 < ε) r t =>
  boundedRealMulL2 (E := ℂ) μ (B.boundedWaveCutoff hε r t)
local notation "C" => fun {ε : ℝ} (hε : 0 < ε) r t i =>
  boundedRealMulL2 (E := ℂ) μ (B.boundedWaveCutoffDerivative hε r t i)

/-- Invariant differentiation in the orthonormal sum-of-squares directions on the
smooth test domain in `L²`. -/
def sumOfSquaresTestDerivative (i : B.SumOfSquaresIndex) : Module.End ℂ D :=
  R.invariantTestL2Derivative μ (B.sumOfSquaresDirection i)

local notation "X" => B.sumOfSquaresTestDerivative μ
local notation "S" => resolvent X
local notation "hS" => resolvent_isPositive X
local notation "hD" => R.denseRange_smoothTestToL2 μ

theorem sumOfSquaresTestDerivative_skew (i : B.SumOfSquaresIndex) (x y : D) :
    ⟪(X i x : H), (y : H)⟫_ℂ = -⟪(x : H), (X i y : H)⟫_ℂ :=
  R.invariantTestL2Derivative_skew μ (B.sumOfSquaresDirection i) x y

omit [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant] in
private theorem boundedRealMulL2_waveCutoff_eq {ε : ℝ} (hε : 0 < ε) (r t : ℝ)
    (f : R.smoothTestFunctions) :
    M hε r t (R.smoothTestToL2 μ f) = R.smoothTestToL2 μ (B.cutoffTest hε r t f) := by
  apply Lp.ext
  filter_upwards [boundedRealMulL2_ae_eq μ (B.boundedWaveCutoff hε r t) (R.smoothTestToL2 μ f),
    R.smoothTestToL2_ae_eq μ f, R.smoothTestToL2_ae_eq μ (B.cutoffTest hε r t f)]
    with g hmul hf hcf
  rw [hmul, hf, hcf, boundedWaveCutoff_apply]
  rfl

omit [μ.IsMulRightInvariant] in
private theorem boundedRealMulL2_waveCutoff_mem {ε : ℝ} (hε : 0 < ε) (r t : ℝ) (x : D) :
    M hε r t (x : H) ∈ D := by
  obtain ⟨f, rfl⟩ := (e).surjective x
  rw [coe_smoothTestL2Equiv, B.boundedRealMulL2_waveCutoff_eq μ hε r t f]
  exact ⟨_, rfl⟩

omit [μ.IsMulRightInvariant] in
private theorem sumOfSquaresTestDerivative_waveCutoff {ε : ℝ} (hε : 0 < ε) (r t : ℝ)
    (x : D) (i : B.SumOfSquaresIndex) :
    (X i ⟨M hε r t (x : H), B.boundedRealMulL2_waveCutoff_mem μ hε r t x⟩ : H) =
      M hε r t (X i x : H) + C hε r t i (x : H) := by
  obtain ⟨f, rfl⟩ := (e).surjective x
  let df := R.invariantTestDerivative (B.sumOfSquaresDirection i) f
  let dcf := R.invariantTestDerivative (B.sumOfSquaresDirection i) (B.cutoffTest hε r t f)
  have hcut : (⟨M hε r t (e f : H), B.boundedRealMulL2_waveCutoff_mem μ hε r t (e f)⟩ : D) =
      e (B.cutoffTest hε r t f) :=
    Subtype.ext (B.boundedRealMulL2_waveCutoff_eq μ hε r t f)
  rw [hcut]
  simp only [sumOfSquaresTestDerivative, invariantTestL2Derivative_smoothTestL2Equiv,
    coe_smoothTestL2Equiv]
  change R.smoothTestToL2 μ dcf = M hε r t (R.smoothTestToL2 μ df) + C hε r t i (R.smoothTestToL2 μ f)
  apply Lp.ext
  filter_upwards [R.smoothTestToL2_ae_eq μ dcf, R.smoothTestToL2_ae_eq μ df,
    R.smoothTestToL2_ae_eq μ f, Lp.coeFn_add (M hε r t (R.smoothTestToL2 μ df))
      (C hε r t i (R.smoothTestToL2 μ f)),
    boundedRealMulL2_ae_eq μ (B.boundedWaveCutoff hε r t) (R.smoothTestToL2 μ df),
    boundedRealMulL2_ae_eq μ (B.boundedWaveCutoffDerivative hε r t i) (R.smoothTestToL2 μ f)]
    with g hdcf hdf hf hadd hm hc
  rw [hdcf, hadd, Pi.add_apply, hm, hc, hdf, hf]
  exact B.invariantTestDerivative_cutoffTest_apply hε r t i f g

omit [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant] in
theorem smoothTestToL2_mem_cartanTubeL2 {r : ℝ} (hr : 0 ≤ r) (f : R.smoothTestFunctions)
    (hf : tsupport (f : G → ℂ) ⊆ R.cartanTube B r) :
    R.smoothTestToL2 μ f ∈ B.cartanTubeL2 μ r := by
  rw [B.mem_cartanTubeL2_iff μ hr]
  filter_upwards [R.smoothTestToL2_ae_eq μ f] with g hfg hg
  rw [hfg]
  exact image_eq_zero_of_notMem_tsupport (fun h => hg (hf h))

omit [μ.IsMulRightInvariant] in
private theorem derivative_smoothTestL2Equiv_mem_cartanTubeL2 {r : ℝ} (hr : 0 ≤ r)
    (f : R.smoothTestFunctions) (hf : tsupport (f : G → ℂ) ⊆ R.cartanTube B r)
    (i : B.SumOfSquaresIndex) : (X i (e f) : H) ∈ B.cartanTubeL2 μ r := by
  simp only [sumOfSquaresTestDerivative, invariantTestL2Derivative_smoothTestL2Equiv,
    coe_smoothTestL2Equiv]
  apply B.smoothTestToL2_mem_cartanTubeL2 μ hr
  exact (R.tsupport_invariantTestDerivative_subset _ f).trans hf

/-- The sum-of-squares wave with smooth test initial data is supported within the
Cartan radius of the initial support enlarged by `|t|`. -/
theorem wave_smoothTestToL2_mem_cartanTubeL2 {r : ℝ} (hr : 0 ≤ r) (f : R.smoothTestFunctions)
    (hf : tsupport (f : G → ℂ) ⊆ R.cartanTube B r) (b t : ℝ) :
    ResolventWave.wave hS b t (R.smoothTestToL2 μ f) ∈ B.cartanTubeL2 μ (r + |t|) :=
  B.wave_mem_cartanTubeL2 μ X hD (B.sumOfSquaresTestDerivative_skew μ)
    (B.boundedRealMulL2_waveCutoff_mem μ) (B.sumOfSquaresTestDerivative_waveCutoff μ)
    hr (e f) (B.smoothTestToL2_mem_cartanTubeL2 μ hr f hf)
    (B.derivative_smoothTestL2Equiv_mem_cartanTubeL2 μ hr f hf) b t

/-- The sum-of-squares wave averaged against a profile supported in `[-T,T]`
enlarges the Cartan support radius of a smooth test function by at most `T`. -/
theorem average_smoothTestToL2_mem_cartanTubeL2 {r T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T)
    (f : R.smoothTestFunctions) (hf : tsupport (f : G → ℂ) ⊆ R.cartanTube B r) (b : ℝ)
    {a : ℝ → ℂ} (ha : Continuous a) (hc : HasCompactSupport a)
    (has : ∀ t, a t ≠ 0 → |t| ≤ T) :
    ResolventWave.average hS (denseRange_resolvent X hD) b a ha hc (R.smoothTestToL2 μ f) ∈
      B.cartanTubeL2 μ (r + T) :=
  B.average_mem_cartanTubeL2 μ X hD (B.sumOfSquaresTestDerivative_skew μ)
    (B.boundedRealMulL2_waveCutoff_mem μ) (B.sumOfSquaresTestDerivative_waveCutoff μ)
    hr hT (e f) (B.smoothTestToL2_mem_cartanTubeL2 μ hr f hf)
    (B.derivative_smoothTestL2Equiv_mem_cartanTubeL2 μ hr f hf) b ha hc has

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
