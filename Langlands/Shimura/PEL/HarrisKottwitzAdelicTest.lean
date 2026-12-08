import Langlands.Shimura.PEL.HarrisKottwitzNormOneComparison
import Langlands.Shimura.PEL.HarrisCentralAverage
import Langlands.Shimura.Unitary.SimilitudeAdelicEnveloping
import Langlands.Global.ReductiveInfiniteAdelicManifold
import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof
import Langlands.Representation.Hecke.CommonInvarianceProof
import Langlands.TraceFormula.DivisionAlgebraSimpleTraceComparisonStatement
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Adelic extensions of the Harris norm-one test -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzReal KottwitzGlobal Langlands.Global
open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.TraceFormula
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.HarmonicAnalysis (SchwartzBruhat)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "G" => D.rationalGroupScheme
local notation "σ" => D.rationalInvolution
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints

private def positiveScalarLog : positiveRealScalars ≃ₜ ℝ where
  toFun r := Real.log (r.val : ℝ)
  invFun x := ⟨Units.mk0 (Real.exp x) (Real.exp_ne_zero x), Real.exp_pos x⟩
  left_inv r := Subtype.ext (Units.ext (Real.exp_log r.property))
  right_inv := Real.log_exp
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro r
    change ContinuousAt (Real.log ∘ fun r : positiveRealScalars => (r.val : ℝ)) r
    have h : ContinuousAt (fun s : positiveRealScalars => (s.val : ℝ)) r :=
      (Units.continuous_val.comp continuous_subtype_val).continuousAt
    exact ContinuousAt.comp (f := fun s : positiveRealScalars => (s.val : ℝ)) (x := r)
      (Real.continuousAt_log (ne_of_gt r.property)) h
  continuous_invFun := by
    apply Continuous.subtype_mk
    rw [Units.continuous_iff]
    exact ⟨Real.continuous_exp, Real.continuous_exp.inv₀ Real.exp_ne_zero⟩

private def realCutoff {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (f : TestFunction σ χ) (b : ℝ → ℂ) (g : D.rationalInvolution.Points ℝ) : ℂ :=
  b (Real.log (scale σ g : ℝ)) * f.toFun (normalized σ g).val

set_option maxHeartbeats 600000 in
private theorem realCutoff_contMDiff {d : ℕ} (hd : SmoothOfRelativeDimension d
    (D.rationalGroupScheme).X.hom)
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (f : TestFunction σ χ) {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) :
    letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ G hd
    ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, ℂ) ∞
      (fun x => D.realCutoff f b (D.infiniteAdelicPointsContinuousEquiv x)) := by
  let := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ G hd
  let e := D.infiniteAdelicPointsContinuousEquiv
  let c := (Algebra.TensorProduct.basis ℝ D.rationalBasis).equivFun
  let ν (x : InfiniteAdelicGroupPoints ℚ G) := (multiplier σ (e x) : ℝ)
  let s (x : InfiniteAdelicGroupPoints ℚ G) := (scale σ (e x) : ℝ)
  let I := 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
  have hν : ContMDiff I 𝓘(ℝ, ℝ) ∞ ν := D.contMDiff_similitudeValues hd .multiplier
  have hspos (x : InfiniteAdelicGroupPoints ℚ G) : 0 < s x := scale_mem_positiveRealScalars σ (e x)
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ s := by
    intro x
    change ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (Real.sqrt ∘ (fun y => |y|) ∘ ν) x
    have hn : ν x ≠ 0 := (multiplier σ (e x)).ne_zero
    have ha := (contDiffAt_abs (n := ⊤) hn).contMDiffAt.comp x (hν x)
    exact (Real.contDiffAt_sqrt (abs_ne_zero.mpr hn)).contMDiffAt.comp x ha
  have hlog : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Real.log (s x)) := by
    intro x
    exact (Real.contDiffAt_log.mpr (hspos x).ne').contMDiffAt.comp x (hs x)
  have hv : ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℚ A) → ℝ) ∞
      (fun x => c (e x).realElement) := by
    have h := contMDiff_pi_module_iff.mpr fun i => D.contMDiff_similitudeValues hd (.unit i)
    convert h using 1
    funext x i
    rw [Module.Basis.equivFun_apply]
    rfl
  have hinv : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => (s x)⁻¹) := by
    intro x
    exact (contDiffAt_inv ℝ (hspos x).ne').contMDiffAt.comp x (hs x)
  have hnorm : ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℚ A) → ℝ) ∞
      (fun x => c (normalized σ (e x)).val.realElement) := by
    refine (hinv.smul hv).congr ?_
    intro x
    symm
    change (s x)⁻¹ • c (e x).realElement =
      c (((scalarPoint σ (scale σ (e x)))⁻¹ * e x).realElement)
    rw [← map_inv, Points.realElement_mul]
    change (s x)⁻¹ • c (e x).realElement =
      c (algebraMap ℝ (ℝ ⊗[ℚ] A) (((scale σ (e x))⁻¹ : ℝˣ) : ℝ) * (e x).realElement)
    rw [← Algebra.smul_def, map_smul, Units.val_inv_eq_inv_val]
  have hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => f.toFun (normalized σ (e x)).val) := by
    intro x₀
    obtain ⟨Ω, F₀, hΩ, h₀, hF₀, hfF₀⟩ := f.smooth _ c (normalized σ (e x₀)).val
    have hO := hΩ.preimage hnorm.continuous
    have he : (fun x => f.toFun (normalized σ (e x)).val) =ᶠ[𝓝 x₀]
        fun x => F₀ (c (normalized σ (e x)).val.realElement) := by
      filter_upwards [hO.mem_nhds h₀] with x hx
      exact hfF₀ (normalized σ (e x)).val hx
    exact ((hF₀.contDiffAt (hΩ.mem_nhds h₀)).contMDiffAt.comp x₀
      (hnorm x₀)).congr_of_eventuallyEq he
  exact (((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp hb).contMDiff.comp hlog).clm_apply hf

private def adelicTestExtension
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (f : TestFunction σ χ) (φ : Gf → ℂ) (b : ℝ → ℂ) (x : AdelicGroupPoints ℚ G) : ℂ :=
  let p := D.adelicPointsContinuousEquiv x
  D.realCutoff f b p.1 * finiteWeightedTest σ χ φ p.2

private theorem adelicTestExtension_central_mul
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (f : TestFunction σ χ) (hf : IsCentrallyCovariant D f) (φ : Gf → ℂ) (b : ℝ → ℂ)
    (z : ↥(Subgroup.center (D.rationalInvolution.Points ℝ) ⊓ normOne D.rationalInvolution))
    (x : AdelicGroupPoints ℚ G) :
    D.adelicTestExtension f φ b (D.adelicPointsContinuousEquiv.symm (z.val, 1) * x) =
      (χ (centreNormOneToCentre D z) : ℂ) * D.adelicTestExtension f φ b x := by
  let g := (D.adelicPointsContinuousEquiv x).1
  have hz : scale σ z.val = 1 :=
    scale_normOne σ (centreNormOneToNormOne D z)
  have hs : scale σ (z.val * g) = scale σ g := by
    rw [scale_mul, hz, one_mul]
  have hn : (normalized σ (z.val * g)).val = z.val * (normalized σ g).val := by
    change (scalarPoint σ (scale σ (z.val * g)))⁻¹ * (z.val * g) =
      z.val * ((scalarPoint σ (scale σ g))⁻¹ * g)
    rw [hs, ← mul_assoc, ← mul_assoc,
      Subgroup.mem_center_iff.mp z.property.1 ((scalarPoint σ (scale σ g))⁻¹)]
  unfold adelicTestExtension
  rw [_root_.map_mul, ContinuousMulEquiv.apply_symm_apply]
  dsimp only [Prod.fst_mul, Prod.snd_mul]
  rw [one_mul]
  unfold realCutoff
  change (b (Real.log (scale σ (z.val * g) : ℝ)) * f.toFun (normalized σ (z.val * g)).val) *
    _ = (χ (centreNormOneToCentre D z) : ℂ) * ((b (Real.log (scale σ g : ℝ)) *
      f.toFun (normalized σ g).val) * _)
  have hcov : f.toFun (z.val * (normalized σ g).val) =
      (χ (centreNormOneToCentre D z) : ℂ) * f.toFun (normalized σ g).val :=
    hf (centreNormOneToCentre D z) (normalized σ g).val
  rw [hs, hn, hcov]
  ac_rfl

set_option maxHeartbeats 1000000 in
private theorem isAdelicTestFunction_adelicTestExtension (hG : IsConnectedReductive G)
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (f : TestFunction σ χ) (φ : SchwartzBruhat Gf)
    {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    IsAdelicTestFunction ℚ G (D.adelicTestExtension f φ b) := by
  classical
  let := D.finite_rat
  obtain ⟨d, hd⟩ := hG.exists_smoothOfRelativeDimension
  let := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ G hd
  let ei := D.infiniteAdelicPointsContinuousEquiv
  let ef := D.finiteAdelicPointsContinuousEquiv
  let w := finiteWeightedTest σ χ (φ : Gf → ℂ)
  have hw : IsLocallyConstant w := isLocallyConstant_finiteWeightedTest σ χ φ.locallyConstant
  have hwc : HasCompactSupport w := hasCompactSupport_finiteWeightedTest σ χ φ.hasCompactSupport
  let wf : SchwartzBruhat (FiniteAdelicGroupPoints ℚ G) :=
    ⟨w ∘ ef, hw.comp_continuous ef.continuous, hwc.comp_homeomorph ef.toHomeomorph⟩
  let := finiteAdelicGroupPoints_totallyDisconnectedSpace ℚ G
  obtain ⟨L, -, -, hL⟩ := Langlands.Hecke.TestFunction.commonCompactOpenBiInvariance
    (FiniteAdelicGroupPoints ℚ G) {wf} ⊤
  have hbi := hL wf (Finset.mem_singleton_self wf)
  have hreal := D.realCutoff_contMDiff hd f hb
  have hrealCont : Continuous (D.realCutoff f b) := by
    refine (hreal.continuous.comp ei.symm.continuous).congr ?_
    intro x
    change D.realCutoff f b (ei (ei.symm x)) = D.realCutoff f b x
    rw [ei.apply_symm_apply]
  have hcont : Continuous (D.adelicTestExtension f φ b) :=
    (hrealCont.comp (continuous_fst.comp D.adelicPointsContinuousEquiv.continuous)).mul
      (hw.continuous.comp (continuous_snd.comp D.adelicPointsContinuousEquiv.continuous))
  have hsupp : HasCompactSupport (D.adelicTestExtension f φ b) := by
    let es := (splitCentreContinuousEquiv σ).symm.toHomeomorph.trans
      (positiveScalarLog.prodCongr (Homeomorph.refl (normOne σ)))
    let e := D.adelicPointsContinuousEquiv.toHomeomorph.trans
      (es.prodCongr (Homeomorph.refl Gf))
    have hprod : HasCompactSupport (fun p : (ℝ × normOne σ) × Gf =>
        (b p.1.1 * f.toFun p.1.2.val) * w p.2) := by
      have hbox := (hbc.prod f.compact).prod hwc
      refine hbox.of_isClosed_subset isClosed_closure
        (closure_minimal ?_ ((isClosed_closure.prod isClosed_closure).prod isClosed_closure))
      intro p hp
      change (b p.1.1 * f.toFun p.1.2.val) * w p.2 ≠ 0 at hp
      have hi := left_ne_zero_of_mul hp
      exact ⟨⟨subset_closure (left_ne_zero_of_mul hi), subset_closure (right_ne_zero_of_mul hi)⟩,
        subset_closure (right_ne_zero_of_mul hp)⟩
    exact hprod.comp_homeomorph e
  refine ⟨⟨hcont, ?_, ⟨L.toSubgroup, L.isOpen, ?_⟩⟩, hsupp, L.toSubgroup, L.isOpen, ?_⟩
  · intro k
    have hplot : (fun x : InfiniteAdelicGroupPoints ℚ G => D.realCutoff f b (ei x)) ∈
        InfinitePlotSmoothFunctions ℚ G :=
      (InfiniteAdelicGroupPoints.isPlotSmooth_iff_contMDiff ℚ G hd
        (fun x => D.realCutoff f b (ei x))).mpr hreal
    have hscaled := (InfinitePlotSmoothFunctions ℚ G).smul_mem (wf k) hplot
    convert hscaled using 1
    funext x
    unfold functionInfiniteSlice adelicTestExtension
    rw [D.adelicPointsContinuousEquiv_pair]
    exact mul_comm _ _
  · intro l hl x
    unfold adelicTestExtension
    rw [_root_.map_mul, D.adelicPointsContinuousEquiv_ofFinite]
    dsimp only [Prod.fst_mul, Prod.snd_mul]
    rw [mul_one]
    have hr := hbi.2 ⟨l, hl⟩ (AdelicGroupPoints.finite ℚ G x)
    change w (ef (AdelicGroupPoints.finite ℚ G x * l)) =
      w (ef (AdelicGroupPoints.finite ℚ G x)) at hr
    rw [_root_.map_mul] at hr
    exact congrArg (D.realCutoff f b (D.adelicPointsContinuousEquiv x).1 * ·)
      hr
  · intro l hl x
    unfold adelicTestExtension
    rw [_root_.map_mul, D.adelicPointsContinuousEquiv_ofFinite]
    dsimp only [Prod.fst_mul, Prod.snd_mul]
    rw [one_mul]
    have hl' := hbi.1 ⟨l, hl⟩ (AdelicGroupPoints.finite ℚ G x)
    change w (ef (l * AdelicGroupPoints.finite ℚ G x)) =
      w (ef (AdelicGroupPoints.finite ℚ G x)) at hl'
    rw [_root_.map_mul] at hl'
    exact congrArg (D.realCutoff f b (D.adelicPointsContinuousEquiv x).1 * ·)
      hl'

local notation "T" => canonicalTorus ℚ G
local notation "j" => canonicalComponent ℚ G

private def positiveScalarHaar (hG : IsConnectedReductive G) : Measure (intrinsicSubgroup ℚ T) :=
  haveI := canonical_finiteIndex ℚ G hG
  intrinsicPositiveHaarMeasure ℚ G T j
    (canonical_characterRestrict_injective ℚ G centralSplitTorusCharacter hG)
    (isSplitComponent_canonicalComponent ℚ G).1.2 (isSplitComponent_canonicalComponent ℚ G).1.1.1

private theorem positiveScalarHaar_isHaarMeasure (hG : IsConnectedReductive G) :
    (D.positiveScalarHaar hG).IsHaarMeasure := by
  let := canonical_finiteIndex ℚ G hG
  exact intrinsicPositiveHaarMeasure_isHaarMeasure ℚ G T j
    (canonical_characterRestrict_injective ℚ G centralSplitTorusCharacter hG)
    (isSplitComponent_canonicalComponent ℚ G).1.2 (isSplitComponent_canonicalComponent ℚ G).1.1.1

private theorem exists_normalizedPositiveCutoff (hD : D.IsDivision) (hG : IsConnectedReductive G) :
    let e := positiveScalarLog ∘ D.canonicalPositiveRealScalarsEquiv hD hG
    ∃ b : ℝ → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∫ a, b (e a) ∂D.positiveScalarHaar hG) = 1 := by
  let mA := D.positiveScalarHaar hG
  let : mA.IsHaarMeasure := D.positiveScalarHaar_isHaarMeasure hG
  let e := (D.canonicalPositiveRealScalarsEquiv hD hG).toHomeomorph.trans positiveScalarLog
  let b₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let q : intrinsicSubgroup ℚ T → ℝ := b₀ ∘ e
  have hqC := b₀.continuous.comp e.continuous
  have hqS := b₀.hasCompactSupport.comp_homeomorph e
  have hqI : Integrable q mA := hqC.integrable_of_hasCompactSupport hqS
  have hq1 : q 1 = 1 := by
    have he : e 1 = 0 := by
      change positiveScalarLog (D.canonicalPositiveRealScalarsEquiv hD hG 1) = 0
      rw [_root_.map_one]
      exact Real.log_one
    change b₀ (e 1) = 1
    rw [he]
    exact b₀.one_of_mem_closedBall (by simp [b₀])
  have hpos : 0 < ∫ a, q a ∂mA := by
    have hqN (a : intrinsicSubgroup ℚ T) : 0 ≤ q a := b₀.nonneg (x := e a)
    rw [integral_pos_iff_support_of_nonneg hqN hqI]
    exact (isOpen_ne_fun hqC continuous_const).measure_pos mA
      ⟨1, show q 1 ≠ 0 by rw [hq1]; exact one_ne_zero⟩
  let c : ℝ := (∫ a, q a ∂mA)⁻¹
  let b : ℝ → ℂ := fun t => (c : ℂ) * (b₀ t : ℂ)
  have hb : ContDiff ℝ ∞ b :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp b₀.contDiff)
  have hbc : HasCompactSupport b :=
    (b₀.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
  refine ⟨b, hb, hbc, ?_⟩
  change (∫ a, (c : ℂ) * (q a : ℂ) ∂mA) = 1
  rw [integral_const_mul, integral_complex_ofReal, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

set_option maxHeartbeats 1000000 in
/-- The adelic extension has the prescribed norm-one average and inherits covariance
under the norm-one part of the real centre. -/
theorem exists_adelicTestFunction_canonicalNormOneAverage_covariance
    (hD : D.IsDivision) (hG : IsConnectedReductive G)
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (f : TestFunction σ χ) (φ : SchwartzBruhat Gf) :
    ∃ ψ : AdelicGroupPoints ℚ G → ℂ, IsAdelicTestFunction ℚ G ψ ∧
      (∀ x : normOneSubgroup ℚ G,
        let y := D.normOneAdelicPointsContinuousEquiv hD hG x
        canonicalNormOneAverage ℚ G hG ψ x =
          f.toFun y.1.val * finiteWeightedTest σ χ φ y.2) ∧
      (IsCentrallyCovariant D f →
        ∀ (z : ↥(Subgroup.center (D.rationalInvolution.Points ℝ) ⊓ normOne D.rationalInvolution))
          (x : AdelicGroupPoints ℚ G),
        ψ (D.adelicPointsContinuousEquiv.symm (z.val, 1) * x) =
          (χ (centreNormOneToCentre D z) : ℂ) * ψ x) := by
  let e := D.canonicalPositiveRealScalarsEquiv hD hG
  let mA := D.positiveScalarHaar hG
  let : mA.IsHaarMeasure := D.positiveScalarHaar_isHaarMeasure hG
  let : IsTopologicalGroup (intrinsicSubgroup ℚ T) :=
    e.toHomeomorph.isInducing.isTopologicalGroup e
  let : MeasurableMul (intrinsicSubgroup ℚ T) :=
    ⟨fun c => (continuous_const.mul continuous_id : Continuous (c * ·)).measurable,
      fun c => (continuous_id.mul continuous_const : Continuous (· * c)).measurable⟩
  obtain ⟨b, hb, hbc, hbI⟩ := D.exists_normalizedPositiveCutoff hD hG
  change (∫ a, b (positiveScalarLog (e a)) ∂mA) = 1 at hbI
  refine ⟨D.adelicTestExtension f φ b, D.isAdelicTestFunction_adelicTestExtension hG f φ hb hbc, ?_,
    fun hf => D.adelicTestExtension_central_mul f hf φ b⟩
  intro x
  dsimp only
  let p := D.adelicPointsContinuousEquiv x.val
  let r : positiveRealScalars := ⟨scale σ p.1, scale_mem_positiveRealScalars σ p.1⟩
  have hy : D.normOneAdelicPointsContinuousEquiv hD hG x = (normalized σ p.1, p.2) := by
    have h := D.canonicalNormOneProjection_chart hD hG x.val
    rw [(canonicalNormOneProjection ℚ G hG).fixes x] at h
    exact h
  rw [hy]
  change
    (∫ a, D.adelicTestExtension f φ b (positivePointMap ℚ G T j a * x.val) ∂mA) =
      f.toFun (normalized σ p.1).val * finiteWeightedTest σ χ φ p.2
  have hψ (a : intrinsicSubgroup ℚ T) :
      D.adelicTestExtension f φ b (positivePointMap ℚ G T j a * x.val) =
        b (positiveScalarLog (e (e.symm r * a))) *
          (f.toFun (normalized σ p.1).val * finiteWeightedTest σ χ φ p.2) := by
    have hs : scale σ (scalarPoint σ (e a).val * p.1) = (e (e.symm r * a)).val := by
      rw [scale_mul, scale_scalarPoint, _root_.map_mul, e.apply_symm_apply]
      exact mul_comm _ _
    have hn : normalized σ (scalarPoint σ (e a).val * p.1) = normalized σ p.1 := by
      calc
        _ = normalized σ (scalarPoint σ ((e a * r).val) * (normalized σ p.1).val) := by
          change _ = normalized σ (scalarPoint σ ((e a).val * scale σ p.1) *
            (normalized σ p.1).val)
          rw [_root_.map_mul, mul_assoc, scalarPoint_mul_normalized]
        _ = _ := normalized_scalarPoint_mul_normOne σ (e a * r) (normalized σ p.1)
    unfold adelicTestExtension
    rw [_root_.map_mul, D.canonicalPositiveRealScalarsEquiv_chart hD hG]
    dsimp only [Prod.fst_mul, Prod.snd_mul]
    rw [one_mul]
    change (b (Real.log (scale σ (scalarPoint σ (e a).val * p.1) : ℝ)) *
      f.toFun (normalized σ (scalarPoint σ (e a).val * p.1)).val) *
        finiteWeightedTest σ χ φ p.2 = _
    rw [hs, hn, mul_assoc]
    rfl
  simp_rw [hψ]
  rw [integral_mul_const, integral_mul_left_eq_self
    (fun a => b (positiveScalarLog (e a))) (e.symm r), hbI, one_mul]

/-- The weighted product of a real test with a finite Schwartz–Bruhat test is the
canonical norm-one average of an adelic test. -/
theorem exists_adelicTestFunction_canonicalNormOneAverage
    (hD : D.IsDivision) (hG : IsConnectedReductive G)
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (f : TestFunction σ χ) (φ : SchwartzBruhat Gf) :
    ∃ ψ : AdelicGroupPoints ℚ G → ℂ, IsAdelicTestFunction ℚ G ψ ∧
      ∀ x : normOneSubgroup ℚ G,
        let y := D.normOneAdelicPointsContinuousEquiv hD hG x
        canonicalNormOneAverage ℚ G hG ψ x =
          f.toFun y.1.val * finiteWeightedTest σ χ φ y.2 := by
  obtain ⟨ψ, hψ, havg, -⟩ :=
    D.exists_adelicTestFunction_canonicalNormOneAverage_covariance hD hG f φ
  exact ⟨ψ, hψ, havg⟩

end Langlands.Shimura.CentralSimpleUnitaryData
