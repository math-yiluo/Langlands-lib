import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic
import Langlands.Covering.KazhdanPatterson.KPRealAngleContinuationPair
import Langlands.LocalFactor.ArchimedeanGamma
import Langlands.Representation.NormalizedIntertwining.Archimedean.RankOneJetIntegralContinuations

/-! # Real root integral inversion with scalar height factors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Set
open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped Real _root_.Topology

variable {n r : ℕ} {i j : Fin r}

local notation "V" => (Fin r → ℂ)
local notation "gap" => (fun ν : V => (n : ℂ) * (ν i - ν j))
local notation "rootArg" => (fun (d : RealCharacterData) (ν : V) => RealCharacterData.exponent d / (n : ℂ) + (ν i - ν j))
local notation "domain" => (fun d : RealCharacterData => Set.ofPred (fun ν : V => -1 < Complex.re (RealCharacterData.exponent d) + Complex.re (gap ν)))

section
variable [NeZero n]

private theorem rootArg_mul (d : RealCharacterData) (ν : V) :
    n * rootArg d ν = d.exponent + gap ν := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  dsimp only
  rw [mul_add, mul_div_cancel₀ _ hn]

theorem kpRealRootArg_re (d : RealCharacterData) (ν : V) :
    (n : ℝ) * (rootArg d ν).re = d.exponent.re + (gap ν).re := by
  simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.add_re] using congrArg Complex.re (rootArg_mul (n := n) (i := i) (j := j) d ν)

private theorem rootArg_den (d : RealCharacterData) (ν : V) (s : ℂ) :
    d.lFactor.denominator (gap ν + s) =
      gammaReal.denominator (n * rootArg d ν + d.parity.val + s) := by
  rw [RealCharacterData.lFactor, realTateL, ReciprocalEntire.denominator_shift, rootArg_mul]
  congr 1
  ring

/-- Continuation from the positive shifted half-space, allowing a common
clearing factor on the two values. -/
theorem kpRealRootValue_eqOn (hij : i ≠ j) (d : RealCharacterData) {M N : V → ℂ}
    (hM : DifferentiableOn ℂ M (domain d)) (hN : DifferentiableOn ℂ N (domain d))
    (he : ∀ ν, 0 < d.exponent.re + (gap ν).re →
      d.lFactor.denominator (gap ν + 1) * M ν = d.lFactor.denominator (gap ν + 1) * N ν) :
    EqOn M N (domain d) := by
  let L : V →L[ℂ] ℂ := (n : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) i - ContinuousLinearMap.proj j)
  let T := Complex.reCLM.comp (L.restrictScalars ℝ)
  have ho : IsOpen (domain d) := isOpen_lt continuous_const (continuous_const.add T.continuous)
  have hc : IsPreconnected (domain d) := by
    have hs : domain d = {ν | -1 - d.exponent.re < T ν} := by
      ext ν
      change (-1 < d.exponent.re + T ν) ↔ _
      simp only [mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    rw [hs]
    exact (convex_halfSpace_gt T.toLinearMap.isLinear _).isPreconnected
  let ν₀ := fun k : Fin r => if k = i then (1 - d.exponent) / (n : ℂ) else 0
  have h₀ : 0 < d.exponent.re + (gap ν₀).re := by
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have heq : gap ν₀ = 1 - d.exponent := by simp [ν₀, hij.symm, mul_div_cancel₀ _ hn]
    rw [heq, Complex.sub_re, Complex.one_re]
    linarith
  have h₀' : ν₀ ∈ domain d := lt_trans (by norm_num : (-1 : ℝ) < 0) h₀
  have hA := Langlands.Analysis.SeveralComplex.analyticOnNhd_of_differentiableOn ho hM
  have hB := Langlands.Analysis.SeveralComplex.analyticOnNhd_of_differentiableOn ho hN
  refine hA.eqOn_of_preconnected_of_eventuallyEq hB hc h₀' ?_
  have hpos : IsOpen {ν : V | 0 < d.exponent.re + (gap ν).re} :=
    isOpen_lt continuous_const (continuous_const.add T.continuous)
  filter_upwards [hpos.mem_nhds h₀] with ν hν
  apply mul_left_cancel₀ _ (he ν hν)
  rw [RealCharacterData.lFactor, realTateL, ReciprocalEntire.denominator_shift]
  apply inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
  change 0 < d.exponent.re + (gap ν).re at hν
  simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) d.parity.val]

private theorem rootArg_hol (d : RealCharacterData) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H {u | -1 < (n : ℝ) * u.re}) :
    DifferentiableOn ℂ (H ∘ rootArg d) (domain d) := by
  refine hH.comp (by fun_prop) fun ν hν => ?_
  change -1 < (n : ℝ) * (rootArg d ν).re
  rw [kpRealRootArg_re]
  exact hν

private theorem cotangent_value (d : RealCharacterData) (ν : V) (b z : ℂ) (F J : ℝ → ℂ)
    (hc : HasCotangentAmplitude J (fun θ => b * F θ) (rootArg d ν))
    (he : gammaReal.denominator (n * rootArg d ν + d.parity.val + 1) * z =
      gammaReal.denominator (n * rootArg d ν + d.parity.val) *
        ∫ θ in Ioo 0 π, (Real.sin θ : ℂ) ^ (rootArg d ν - 1) * F θ) :
    d.lFactor.denominator (gap ν + 1) * (b * z) = d.lFactor.denominator (gap ν) * ∫ t, J t := by
  have h₀ := rootArg_den (n := n) (i := i) (j := j) d ν 0
  simp only [add_zero] at h₀
  rw [rootArg_den, h₀, hc.integral_eq_angleIntegral, mul_left_comm _ b, he, mul_left_comm b]
  congr 1
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  simp only [angleIntegrand, smul_eq_mul, mul_left_comm b]

end

/-- Inversion in real root coordinates. The two holomorphic multipliers allow
the height of a fixed base point and the reverse change of flat parameter. -/
def KPRealCotangentContinuationPairStatement [NeZero n] : Prop :=
  i ≠ j → ∀ (d : RealCharacterData) (F : ℝ → ℂ), KPRealAngleAmplitude n d.parity.val F →
  ∀ (B : V → ℂ), Differentiable ℂ B → ∀ (M : V → ℝ → ℂ),
    (∀ t, DifferentiableOn ℂ (fun ν => M ν t) (domain d)) →
    (∀ ν, 0 < d.exponent.re + (gap ν).re → ∀ t, ∃ J : ℝ → ℂ,
      HasCotangentAmplitude J (fun θ => B ν * F (θ + t)) (rootArg d ν) ∧
      d.lFactor.denominator (gap ν + 1) * M ν t = d.lFactor.denominator (gap ν) * ∫ x, J x) →
    ∀ ν ∈ domain d, d.exponent.re + (gap ν).re < 1 →
    ∀ (C : V → ℂ), Differentiable ℂ C → ∀ (K : V → ℝ → ℂ),
      (∀ η, 0 < d.inverse.exponent.re + (gap η).re →
        HasCotangentAmplitude (K η) (fun θ => C η * M ν (θ - π)) (rootArg d.inverse η)) →
      ∃ N : V → ℂ, DifferentiableOn ℂ N (domain d.inverse) ∧
        (∀ η, 0 < d.inverse.exponent.re + (gap η).re →
          Measurable (K η) ∧ Integrable (K η) ∧
          d.inverse.lFactor.denominator (gap η + 1) * N η =
            d.inverse.lFactor.denominator (gap η) * ∫ t, K η t) ∧
        ∀ ν' : V, ν' i = ν j → ν' j = ν i → N ν' = C ν' * B ν * (n * F 0)

theorem kpRealCotangentContinuationPair [NeZero n] :
    KPRealCotangentContinuationPairStatement (n := n) (i := i) (j := j) := by
  intro hij d F hF B hB M hM hval ν hν hν' C hC K hK
  obtain ⟨H, hd, hi, hrev⟩ := kpRealAngleContinuationPair n _ F hF
  have hpos (e : RealCharacterData) (η : V) (hη : 0 < e.exponent.re + (gap η).re) :
      0 < (rootArg e η).re := by
    rw [← kpRealRootArg_re] at hη
    exact pos_of_mul_pos_right hη (Nat.cast_nonneg _)
  have he (t : ℝ) : M ν t = B ν * H (rootArg d ν) t := by
    refine kpRealRootValue_eqOn hij d (hM t) (hB.differentiableOn.mul
      (rootArg_hol (i := i) (j := j) d (hd t))) ?_ hν
    intro η hη
    obtain ⟨J, hJ, hvalJ⟩ := hval η hη t
    exact hvalJ.trans (cotangent_value d η (B η) _ (fun θ => F (θ + t)) J hJ
      (hi _ (hpos d η hη) t)).symm
  obtain ⟨hc, G, hG, hGi, hinv⟩ := hrev (rootArg d ν)
    (by rw [kpRealRootArg_re]; exact hν) (by rw [kpRealRootArg_re]; exact hν')
  refine ⟨fun η => C η * B ν * G (rootArg d.inverse η),
    (hC.differentiableOn.mul_const _).mul (rootArg_hol d.inverse hG), ?_, ?_⟩
  · intro η hη
    let b := C η * B ν
    let A := fun θ => b * H (rootArg d ν) (θ - π)
    have hA : Continuous A := continuous_const.mul (hc.comp (continuous_id.sub continuous_const))
    have hcot : HasCotangentAmplitude (K η) A (rootArg d.inverse η) := by
      intro θ hθ
      rw [hK η hη θ hθ]
      simp only [he, A, b, mul_assoc]
    have hv := hpos d.inverse η hη
    refine ⟨?_, hcot.integrable hA hv, cotangent_value d.inverse η b _
      (fun θ => H (rootArg d ν) (θ - π)) (K η) hcot (hGi _ hv)⟩
    have hk : K η = fun x => (Real.sin (cotangentAngle x) : ℂ) ^ (rootArg d.inverse η + 1) *
        A (cotangentAngle x) := by
      funext x
      simpa only [cotan_cotangentAngle, smul_eq_mul] using hcot _ (cotangentAngle_mem_Ioo x)
    rw [hk]
    exact ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_cotangentAngle)
      ).measurable.pow_const _).mul (hA.comp continuous_cotangentAngle).measurable
  · intro ν' hi' hj'
    have hneg : rootArg d.inverse ν' = -(rootArg d ν) := by
      change -d.exponent / (n : ℂ) + (ν' i - ν' j) = _
      rw [hi', hj']
      ring
    simp only [hneg, hinv]

end Langlands.KazhdanPatterson
