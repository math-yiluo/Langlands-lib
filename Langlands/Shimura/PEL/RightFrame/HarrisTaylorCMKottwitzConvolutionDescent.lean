import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSmoothLift
import Langlands.Analysis.Local.QuotientProductFactor
import Langlands.TraceFormula.GeneralLinearTensorSimpleTraceFormulaReduction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Convolution factorization of a Harris quotient test -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField Set Topology MeasureTheory
open scoped Classical TensorProduct ContDiff CompactlySupported Pointwise
open Langlands.Analysis Langlands.QuotientIntegration

section PartialConvolution

variable {P H : Type*} [Group P] [Group H]
    [TopologicalSpace P] [TopologicalSpace H] [IsTopologicalGroup P] [IsTopologicalGroup H]
    [T2Space H] [SecondCountableTopology P] [SecondCountableTopology H]
    [MeasurableSpace P] [MeasurableSpace H] [BorelSpace P] [BorelSpace H]
    (α : Measure P) (μ : Measure H)
    [α.IsHaarMeasure] [SigmaFinite α] [μ.IsHaarMeasure] [SigmaFinite μ]

private theorem partialIntegral_convolution (F B : C_c(P × H, ℂ)) (x : H) :
    (∫ r, ∫ y, F y * B (y⁻¹ * (r, x)) ∂α.prod μ ∂α) =
      ∫ h, compactIntegralFullFactor P α F h * compactIntegralFullFactor P α B (h⁻¹ * x) ∂μ := by
  let k (p : P × (P × H)) := F p.2 * B (p.2⁻¹ * (p.1, x))
  have hK : IsCompact ((Prod.fst '' tsupport F * Prod.fst '' tsupport B) ×ˢ tsupport F) :=
    ((F.hasCompactSupport.image continuous_fst).mul
      (B.hasCompactSupport.image continuous_fst)).prod F.hasCompactSupport
  have hk : HasCompactSupport k := by
    apply HasCompactSupport.intro hK
    intro p hp
    by_contra hn
    obtain ⟨hF, hB⟩ := mul_ne_zero_iff.mp hn
    have hpF := subset_tsupport _ hF
    have hpB := subset_tsupport _ hB
    exact hp ⟨⟨p.2.1, ⟨p.2, hpF, rfl⟩, (p.2⁻¹ * (p.1, x)).1,
      ⟨p.2⁻¹ * (p.1, x), hpB, rfl⟩, by simp⟩, hpF⟩
  have hkc : Continuous k := (F.continuous.comp continuous_snd).mul
    (B.continuous.comp (continuous_snd.inv.mul (continuous_fst.prodMk continuous_const)))
  have hI : Integrable k (α.prod (α.prod μ)) := hkc.integrable_of_hasCompactSupport hk
  let b := compactIntegralFullFactor P α B
  have hJc : Continuous (fun y : P × H => F y * b (y.2⁻¹ * x)) :=
    F.continuous.mul (b.continuous.comp (continuous_snd.inv.mul continuous_const))
  have hJ : Integrable (fun y : P × H => F y * b (y.2⁻¹ * x)) (α.prod μ) :=
    hJc.integrable_of_hasCompactSupport F.hasCompactSupport.mul_right
  calc
    _ = ∫ y : P × H, ∫ r, F y * B (y⁻¹ * (r, x)) ∂α ∂α.prod μ :=
      integral_integral_swap hI
    _ = ∫ y : P × H, F y * b (y.2⁻¹ * x) ∂α.prod μ := by
      congr 1
      funext y
      rw [integral_const_mul]
      congr 1
      exact integral_mul_left_eq_self (μ := α) (fun r => B (r, y.2⁻¹ * x)) y.1⁻¹
    _ = ∫ h, ∫ r, F (r, h) * b (h⁻¹ * x) ∂α ∂μ := integral_prod_symm _ hJ
    _ = _ := by
      simp only [compactIntegralFullFactor_apply, integral_mul_const, b]

end PartialConvolution

namespace Langlands.Shimura.CentralSimpleUnitaryData

open scoped CategoryTheory.MonObj
open AlgebraInvolution KottwitzReal Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Analysis.DixmierMalliavin
open Langlands.Automorphic.GroupSchemeFunctions Langlands.JacquetLanglands

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

set_option hygiene false in
local notation "σ" => D.rationalInvolution
set_option hygiene false in
local notation "G" => D.rationalGroupScheme
set_option hygiene false in
local notation "A₀" => AdelicGroupPoints ℚ (D.rationalGroupScheme)
set_option hygiene false in
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
set_option hygiene false in
local notation "H" => KottwitzGlobal.QuotientPoints D.rationalInvolution
local notation "P" => (positiveRealScalars : Type)

local instance : MeasurableSpace P := borel _
local instance : BorelSpace P := ⟨rfl⟩

private theorem isOpenEmbedding_positiveVal : IsOpenEmbedding (fun r : P => (r.val : ℝ)) :=
  Units.isOpenEmbedding_val.comp
    (isOpen_lt continuous_const Units.continuous_val).isOpenEmbedding_subtypeVal

local instance : LocallyCompactSpace P := isOpenEmbedding_positiveVal.locallyCompactSpace
local instance : SecondCountableTopology P := isOpenEmbedding_positiveVal.isEmbedding.secondCountableTopology

private def radialBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private theorem hasCompactSupport_radialBump :
    HasCompactSupport (fun r : P => radialBump (r.val : ℝ)) := by
  let U := Metric.closedBall (1 : ℝ) (1 / 2)
  have hU : U ⊆ Set.range (fun r : P => (r.val : ℝ)) := by
    intro x hx
    have hx' : |x - 1| ≤ 1 / 2 := by simpa [U, Real.dist_eq] using hx
    have hp : 0 < x := by linarith [(abs_le.mp hx').1]
    exact ⟨⟨Units.mk0 x hp.ne', hp⟩, rfl⟩
  have hc : IsCompact ((fun r : P => (r.val : ℝ)) ⁻¹' U) :=
    isOpenEmbedding_positiveVal.isEmbedding.isInducing.isCompact_preimage'
      (isCompact_closedBall _ _) hU
  apply HasCompactSupport.intro hc
  intro r hr
  apply image_eq_zero_of_notMem_tsupport
  rwa [radialBump.tsupport_eq]

/-- A smooth radial cutoff whose integral for the positive real Haar measure is one. -/
def kottwitzRadialCutoff (x : ℝ) : ℂ :=
  ((∫ r : P, radialBump (r.val : ℝ) ∂Measure.haar)⁻¹ * radialBump x : ℝ)

private theorem contDiff_kottwitzRadialCutoff : ContDiff ℝ ∞ kottwitzRadialCutoff :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul radialBump.contDiff)

private theorem hasCompactSupport_kottwitzRadialCutoff :
    HasCompactSupport (fun r : P => kottwitzRadialCutoff (r.val : ℝ)) :=
  (hasCompactSupport_radialBump.mul_left (f := fun _ =>
    (∫ r : P, radialBump (r.val : ℝ) ∂Measure.haar)⁻¹)).comp_left Complex.ofReal_zero

private theorem integral_kottwitzRadialCutoff :
    (∫ r : P, kottwitzRadialCutoff (r.val : ℝ) ∂Measure.haar) = 1 := by
  have hc : Continuous (fun r : P => radialBump (r.val : ℝ)) :=
    (radialBump.contDiff (n := 0)).continuous.comp isOpenEmbedding_positiveVal.continuous
  have hI := hc.integrable_of_hasCompactSupport («μ» := (Measure.haar : Measure P))
    hasCompactSupport_radialBump
  have hp := integral_pos_of_integrable_nonneg_nonzero hc hI
    (fun r => radialBump.nonneg' (r.val : ℝ)) (x := (1 : P))
    (by
      change radialBump (1 : ℝ) ≠ 0
      rw [radialBump.one_of_mem_closedBall
        (Metric.mem_closedBall_self radialBump.rIn_pos.le)]
      exact one_ne_zero)
  simp only [kottwitzRadialCutoff, integral_complex_ofReal, integral_const_mul,
    inv_mul_cancel₀ hp.ne', Complex.ofReal_one]

set_option maxHeartbeats 700000 in
/-- Finite convolution factorization of the restricted real test times the finite test. -/
theorem exists_kottwitzQuotient_sum_convolution
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    (hG : IsConnectedReductive G)
    (μH : Measure H) [μH.IsHaarMeasure]
    {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ} (f : TestFunction σ χ)
    (v : C_c(Gf, ℂ)) (L R : OpenSubgroup Gf)
    (hL : ∀ l ∈ L, ∀ g, v (l * g) = v g) (hR : ∀ l ∈ R, ∀ g, v (g * l) = v g) :
    ∃ (m : ℕ) (Φ Ψ : Fin m → C_c(H, ℂ)), ∀ x : H,
      f.toFun x.1.val * v x.2 = ∑ i, ∫ y, Φ i y * Ψ i (y⁻¹ * x) ∂μH := by
  have := D.finite_rat
  let φ := D.kottwitzAdelicLift kottwitzRadialCutoff f v
  have hφ : IsAdelicTestFunction ℚ G φ := D.isAdelicTestFunction_kottwitzAdelicLift
    hG.smoothDimension_spec f contDiff_kottwitzRadialCutoff hasCompactSupport_kottwitzRadialCutoff
      v L R hL hR
  obtain ⟨m, F, B, -, hsum⟩ := hφ.exists_eq_sum_convolution hG
  let e := D.kottwitzSplitCoordinates
  let α : Measure P := Measure.haar
  let β : Measure A₀ := Measure.haar
  let : (β.map e).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map β e
  obtain ⟨c, hc⟩ : ∃ c : NNReal, β.map e = c • α.prod μH :=
    ⟨_, Measure.isMulLeftInvariant_eq_smul _ _⟩
  let t (U : C_c(A₀, ℂ)) : C_c(P × H, ℂ) :=
    ⟨⟨U ∘ e.symm, U.continuous.comp e.symm.continuous⟩,
      U.hasCompactSupport.comp_homeomorph e.symm.toHomeomorph⟩
  refine ⟨m, fun i => (c : ℂ) • compactIntegralFullFactor P α (t (F i)),
    fun i => compactIntegralFullFactor P α (t (B i)), ?_⟩
  have he (r : P) (x : H) : φ (e.symm (r, x)) =
      ∑ i, (c : ℂ) * ∫ z : P × H, t (F i) z * t (B i) (z⁻¹ * (r, x)) ∂α.prod μH := by
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i _
    have hchange : (∫ a : A₀, F i a * B i (a⁻¹ * e.symm (r, x)) ∂β) =
      ∫ z : P × H, t (F i) z * t (B i) (z⁻¹ * (r, x)) ∂(β.map e) := by
      rw [show (⇑e : A₀ → P × H) = e.toHomeomorph.toMeasurableEquiv from rfl, integral_map_equiv]
      change (∫ a : A₀, F i a * B i (a⁻¹ * e.symm (r, x)) ∂β) =
        ∫ a : A₀, F i (e.symm (e a)) * B i (e.symm ((e a)⁻¹ * (r, x))) ∂β
      simp only [_root_.map_mul, _root_.map_inv, ContinuousMulEquiv.symm_apply_apply]
    rw [hchange, hc, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  intro x
  calc
    _ = ∫ r : P, φ (e.symm (r, x)) ∂α := by
      simp only [φ, e, kottwitzAdelicLift_split, integral_mul_const, α, integral_kottwitzRadialCutoff,
        one_mul]
    _ = ∑ i, (c : ℂ) * ∫ r : P, ∫ z : P × H,
        t (F i) z * t (B i) (z⁻¹ * (r, x)) ∂α.prod μH ∂α := by
      simp_rw [he]
      rw [integral_finsetSum]
      · simp only [integral_const_mul]
      · intro i _
        let U (p : P × H) := ∫ z : P × H, t (F i) z * t (B i) (z⁻¹ * p) ∂α.prod μH
        have hconv := continuous_convolution_compactlySupported (α.prod μH) (t (F i)) (t (B i))
        have hcomp : HasCompactSupport U :=
          hasCompactSupport_convolution_compactlySupported (α.prod μH) (t (F i)) (t (B i))
        have hh : HasCompactSupport (fun r : P => U (r, x)) :=
          HasCompactSupport.intro (hcomp.image continuous_fst) fun r hr =>
            image_eq_zero_of_notMem_tsupport (f := U) (fun h => hr ⟨(r, x), h, rfl⟩)
        have hc' : Continuous (fun r : P => U (r, x)) :=
          hconv.comp (continuous_id.prodMk continuous_const)
        exact (hc'.integrable_of_hasCompactSupport hh).const_mul _
    _ = _ := by
      simp only [partialIntegral_convolution α μH, CompactlySupportedContinuousMap.smul_apply,
        smul_eq_mul, mul_assoc, integral_const_mul]

end Langlands.Shimura.CentralSimpleUnitaryData
