import Langlands.Stabilization.Local.WeightedCharacters.PairedRatio
import Langlands.Stabilization.Local.WeightedCharacters.SpectralShiftProof
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Cancellation for the symmetric pair of opposite weights -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Global.FunctionalEquationComparison
open Filter _root_.Polynomial
open scoped _root_.Topology ComplexConjugate

universe v

variable {f g : ℂ → ℂ} {z : ℂ}

private lemma half_shift (c : ℂ) (hf : DifferentiableAt ℂ f z) (h0 : f z ≠ 0) :
    HasDerivAt (fun s => f (z + c * s) / f (z + c * s / 2)) (c * logDeriv f z / 2) 0 := by
  have u := (hasDerivAt_id' (0 : ℂ)).const_mul c
  have h₁ := (u.const_add z)
  have h₂ := (u.div_const 2).const_add z
  have d₁ := HasDerivAt.comp (0 : ℂ) (h := fun s => z + c * s) (h₂ := f) (h₂' := deriv f z)
    (by simpa using hf.hasDerivAt) h₁
  have d₂ := HasDerivAt.comp (0 : ℂ) (h := fun s => z + c * s / 2) (h₂ := f) (h₂' := deriv f z)
    (by simpa using hf.hasDerivAt) h₂
  have d := d₁.div d₂ (by simpa using h0)
  simp only [Function.comp_apply, mul_zero, zero_div, add_zero, mul_one] at d
  rw [show c * logDeriv f z / 2 =
      (deriv f z * c * f z - f z * (deriv f z * (c / 2))) / (f z) ^ 2 by
    rw [logDeriv_apply]
    field_simp
    ring]
  exact d

private lemma variation_deriv (c : ℂ) (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g (-z)) (h0 : f z ≠ 0) (h1 : g (-z) ≠ 0) :
    HasDerivAt (pairedVariation f g c z) ((logDeriv f z + c * logDeriv g (-z)) / 2) 0 := by
  simpa [h0, h1, add_div] using! (half_shift 1 hf h0).mul (half_shift c hg h1)

private def reflected (f : ℂ → ℂ) : ℂ → ℂ := fun w => conj (f (conj w))

private lemma analytic_reflected (hf : AnalyticAt ℂ f (conj z)) : AnalyticAt ℂ (reflected f) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 z) (𝓝 (conj z)) := Complex.continuous_conj.continuousAt
  filter_upwards [hc.eventually hf.eventually_analyticAt] with w hw
  simpa only [starRingEnd_self_apply] using! hw.differentiableAt.conj_conj

private lemma mero_reflected (hf : Meromorphic f) : Meromorphic (reflected f) := by
  intro w
  obtain ⟨n, h⟩ := hf (conj w)
  refine ⟨n, ?_⟩
  have e := analytic_reflected h
  unfold reflected at e ⊢
  simpa [smul_eq_mul] using e

private lemma conj_punctured (z : ℂ) : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (starRingEnd ℂ).injective.ne hs

private lemma order_conj (hf : NonzeroMeromorphic f) (hg : Meromorphic g)
    (he : MeromorphicEq g (reflected f)) (z : ℂ) :
    meromorphicOrderAt f (conj z) = meromorphicOrderAt g z := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (hf.2 (conj z))
  obtain ⟨u, hu, h0, h⟩ := (meromorphicOrderAt_eq_int_iff (hf.1 (conj z))).mp hn.symm
  rw [← hn, eq_comm, meromorphicOrderAt_eq_int_iff (hg z)]
  refine ⟨reflected u, analytic_reflected hu, by simpa [reflected] using h0, ?_⟩
  filter_upwards [he z, (conj_punctured z).eventually h] with w hw h'
  simp [hw, reflected, h', smul_eq_mul]

private lemma eval_conj (p : ℂ[X]) (n : ℕ) (s : ℂ) :
    (p.map (starRingEnd ℂ)).eval ((n : ℂ) ^ (-s)) = conj (p.eval ((n : ℂ) ^ (-conj s))) := by
  have hc : (n : ℂ) ^ (-s) = conj ((n : ℂ) ^ (-conj s)) := by
    simpa only [map_neg, map_natCast] using Complex.conj_cpow (n : ℂ) (-s)
      (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne)
  rw [hc, eval_map_apply]

variable {ι : Type v} {N : ι → ℕ} {p q : ι → ℂ[X]} {L M : ℂ → ℂ}

private lemma reflected_L (hL : HasPartialL N p L) (hq : ∀ i, q i = (p i).map (starRingEnd ℂ)) :
    HasPartialL N q (reflected L) := by
  refine ⟨mero_reflected hL.1, ?_⟩
  filter_upwards [hL.2] with a ha
  intro s hs
  obtain ⟨h₁, h₂, h₃⟩ := ha (conj s) (by simpa using hs)
  simp only [hq, eval_conj, reflected]
  refine ⟨fun i => by simpa using h₁ i, by simpa using h₂, ?_⟩
  simpa only [Function.comp_def, map_inv₀] using h₃.map (starRingEnd ℂ) Complex.continuous_conj

private lemma reflected_ratio (hL : HasPartialL N p L) (hM : HasPartialL N q M)
    (hq : ∀ i, q i = (p i).map (starRingEnd ℂ)) :
    MeromorphicEq (weightRatio M) (reflected (weightRatio L)) := by
  have h := hM.unique (reflected_L hL hq)
  intro z
  have ht : Tendsto (fun s : ℂ => s + 1) (𝓝[≠] z) (𝓝[≠] (z + 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.add continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using hs
  filter_upwards [h z, ht.eventually (h (z + 1))] with s hs hs'
  simp [weightRatio, hs, hs', reflected]

private lemma cancel_pair (hf : NonzeroMeromorphic f) (hg : NonzeroMeromorphic g)
    (he : meromorphicOrderAt f z = meromorphicOrderAt g (-z)) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H z ∧ pairedLogDeriv f g =ᶠ[𝓝[≠] z] H ∧
      ∀ᶠ w in 𝓝[≠] z, HasDerivAt (pairedVariation f g 1 w) (H w) 0 := by
  let G := fun w => g (-w)
  have hm : MeromorphicAt G z := (hg.1 (-z)).comp_analyticAt (g := fun w => -w) (by fun_prop)
  have hG : meromorphicOrderAt G z = meromorphicOrderAt g (-z) :=
    meromorphicOrderAt_comp_of_deriv_ne_zero (g := fun w => -w) (f := g) (x := z)
      (by fun_prop) (by simp)
  have hq : meromorphicOrderAt (f / G) z = 0 := by
    rw [meromorphicOrderAt_div (hf.1 z) hm, hG, he]
    exact LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top (hg.2 (-z))
  obtain ⟨u, hu, h0, hrel⟩ := (meromorphicOrderAt_eq_int_iff (n := 0) ((hf.1 z).div hm)).mp
    (by simpa using hq)
  have hqu : (f / G) =ᶠ[𝓝[≠] z] u := by
    filter_upwards [hrel] with w hw using by simpa using hw
  have ht : Tendsto (fun w : ℂ => -w) (𝓝[≠] z) (𝓝[≠] (-z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_neg.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using hs
  let H := fun w => logDeriv u w / 2
  have hH : AnalyticAt ℂ H z := (hu.deriv.div hu h0).div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0)
  have hreg : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ f w ∧ DifferentiableAt ℂ g (-w) ∧
      f w ≠ 0 ∧ g (-w) ≠ 0 := by
    filter_upwards [(hf.1 z).eventually_analyticAt, ht.eventually (hg.1 (-z)).eventually_analyticAt,
      hf.eventually_ne_zero z, ht.eventually (hg.eventually_ne_zero (-z))] with w h₁ h₂ h₃ h₄
    exact ⟨h₁.differentiableAt, h₂.differentiableAt, h₃, h₄⟩
  have hp : pairedLogDeriv f g =ᶠ[𝓝[≠] z] H := by
    filter_upwards [hreg, logDeriv_congr_nhdsNE hqu] with w hw hd
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hw
    have dG : DifferentiableAt ℂ G w := h₂.comp w (show DifferentiableAt ℂ (fun t : ℂ => -t) w by fun_prop)
    change (logDeriv f w + logDeriv g (-w)) / 2 = logDeriv u w / 2
    rw [← hd, logDeriv_div w h₃ h₄ h₁ dG, show logDeriv G w = -logDeriv g (-w) from
      logDeriv_comp_neg g w, sub_neg_eq_add]
  refine ⟨H, hH, hp, ?_⟩
  filter_upwards [hreg, hp] with w hw heq
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hw
  rw [← heq]
  simpa only [pairedLogDeriv, one_mul] using variation_deriv 1 h₁ h₂ h₃ h₄

/-- The derivative of the paired variation for every increment factor, and
the holomorphic continuation of the symmetric logarithmic derivative through
each point of the imaginary axis. -/
theorem pairedRatio : PairedRatioStatement.{v} := by
  intro ι N _ p q L M hL hM f g
  refine ⟨fun c _ => variation_deriv c, ?_⟩
  intro hq
  have hf : NonzeroMeromorphic f := weightRatio_nonzero hL.nonzeroMeromorphic
  have hg : NonzeroMeromorphic g := weightRatio_nonzero hM.nonzeroMeromorphic
  have he : MeromorphicEq g (reflected f) := reflected_ratio hL hM hq
  refine ⟨he, ?_⟩
  intro z hz
  have h0 : conj (-z) = z := by apply Complex.ext <;> simp [hz]
  have h := order_conj hf hg.1 he (-z)
  rw [h0] at h
  exact ⟨h, cancel_pair hf hg h⟩

end Langlands.Stabilization.Local.WeightedCharacters
