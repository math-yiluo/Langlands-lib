import Langlands.Endoscopy.SL2Normalization
import Langlands.Endoscopy.SL2ContinuationProof
import Langlands.Endoscopy.SL2CoefficientProof
import Langlands.LocalFactor.Abelian.GaussEpsilon
import Langlands.LocalFactor.Abelian.ZetaMeromorphic
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The modified gamma normalization for the split rank-one intertwiner -/

open MeasureTheory Filter Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian
open scoped Topology

namespace Langlands.Endoscopy.SL2

universe u

section Scalar

variable {K : Type u} [Field K] [TopologicalSpace K]

private theorem realizes_smul [ValuativeRel K] [IsNonarchimedeanLocalField K]
    {χ : Quasicharacter K} {s : ℂ}
    {J : (G K → ℂ) → G K → ℂ} (h : RealizesIntertwiner χ s J) (c : ℂ) :
    RealizesIntertwiner χ s (fun f => c • J f) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨c • A, fun v => ?_⟩
  exact congrArg (fun f => c • f) (hA v)

/-- The difference and its integral are homogeneous even before restricting to sections. -/
private theorem stableOmega_scalar [MeasurableSpace K] [BorelSpace K]
    (ψ : UnitaryAdditiveCharacter K) (μ : AdditiveHaarMeasure K) (c : ℂ) (f : G K → ℂ) :
    stableOmega ψ μ (c • f) = c * stableOmega ψ μ f := by
  simp only [stableOmega, omega, difference, Pi.smul_apply, smul_eq_mul,
    ← mul_sub, mul_assoc, integral_const_mul, mul_div_assoc]

end Scalar

section Euler

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
  (χ : @Quasicharacter F.Carrier _ T.topology)

private theorem regular_right (hχ : ∀ a : F.Carrierˣ, ‖(χ a : ℂ)‖ = 1)
    (s : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ (lFactor T χ) s ∧ lFactor T χ s ≠ 0 := by
  have hq : 0 < Real.log (T.residueCardinality : ℝ) :=
    Real.log_pos (by exact_mod_cast T.residueCardinality_gt_one)
  have hc : ConvergesAt T (uniformizerUnit T) χ s := by
    rw [ConvergesAt, hχ, one_mul, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) hq
  have hr := regularPoint_of_convergesAt T _ χ (T.multiplicativeConductor χ) s hc
  exact ⟨analyticAt_lFactorAt_of_regular T _ χ _ s hr, lFactorAt_ne_zero_of_regular T _ χ _ s hr⟩

/-- The reciprocal Euler factor is entire and nonzero at one, so its zeros are isolated. -/
private theorem euler_punctured (hχ : ∀ a : F.Carrierˣ, ‖(χ a : ℂ)‖ = 1) (z : ℂ) :
    ∀ᶠ s in 𝓝[≠] z, lFactor T χ s ≠ 0 := by
  have hD : AnalyticOnNhd ℂ (fun s => (lFactor T χ s)⁻¹) Set.univ := by
    intro s _
    by_cases ha : T.multiplicativeConductor χ = 0
    · simp only [lFactor, lFactorAt, ha, ite_true, inv_inv]
      exact analyticAt_euler_denominator T _ χ s
    · simp only [lFactor, lFactorAt, ha, ite_false, inv_one]
      exact analyticAt_const
  by_contra h
  have hz : ∃ᶠ s in 𝓝[≠] z, (lFactor T χ s)⁻¹ = 0 := by
    simpa only [inv_eq_zero, Filter.Frequently, ne_eq] using h
  have hzero := hD.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ z) hz
  exact inv_ne_zero (regular_right T χ hχ 1 (by simp)).2 (hzero (Set.mem_univ 1))

private theorem normalizedR_agrees (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (μ : @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology))
    (s : ℂ) (hs : lFactor T χ s ≠ 0) (f : G F.Carrier → ℂ) :
    letI := T.topology
    letI := borel F.Carrier
    normalizedR T χ ψ μ s f =
      LocalFactor.arthurGamma (lFactor T χ) (epsilon T χ ψ μ.measure) s •
        continuedJ T χ μ s f := by
  let := T.topology
  let := borel F.Carrier
  rw [continuedJ, smul_smul, LocalFactor.arthurGamma, div_mul_cancel₀ _ hs]
  rfl

end Euler

/-- Normalize the regularized integral and specialize the cleared coefficient relation. -/
theorem normalization {p : ℕ} [Fact p.Prime]
    (F : PadicField.{u} p) (T : F.TopologicalData) :
    NormalizationStatement F T := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  intro χ ψ μ hχ hself
  have hJ := continuation F T χ μ hχ
  have hC := (coefficient F T χ ψ μ hχ hself).2.1
  have hdual : ∀ a : F.Carrierˣ, ‖(χ⁻¹ a : ℂ)‖ = 1 := by
    intro a
    change ‖(↑((χ a)⁻¹) : ℂ)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, hχ, inv_one]
  have strip : ∀ s : ℂ, -1 < s.re → s.re < 1 →
      lFactor T χ (1 + s) ≠ 0 ∧ lFactor T χ⁻¹ (1 - s) ≠ 0 ∧
      ∀ f, IsSection χ s f → stableOmega ψ μ (normalizedR T χ ψ μ s f) =
        lFactor T χ (1 + s) / lFactor T χ⁻¹ (1 - s) * stableOmega ψ μ f := by
    intro s hs ht
    have hp : 0 < (1 + s).re := by rw [Complex.add_re, Complex.one_re]; linarith
    have hm : 0 < (1 - s).re := by rw [Complex.sub_re, Complex.one_re]; exact sub_pos.mpr ht
    refine ⟨(regular_right T χ hχ _ hp).2, (regular_right T χ⁻¹ hdual _ hm).2, ?_⟩
    intro f hf
    rw [normalizedR, stableOmega_scalar, mul_comm (epsilon T χ ψ μ.measure s),
      mul_assoc, hC s f hf, div_eq_mul_inv, mul_assoc]
  refine ⟨?_, ?_, ?_, strip, ?_⟩
  · intro s hs f hf
    obtain ⟨hL, _, he⟩ := (hJ.1 s f hf).2 hs
    rw [normalizedR_agrees T χ ψ μ s hL f, he]
  · intro f hf g
    have hJg := (hJ.2.2.2 f hf).1.2.1 g
    have hreg : ∀ z : ℂ, AnalyticAt ℂ (fun s => regularizedJ T χ μ s (f s) g) z := by
      intro z
      have h := (hJg (-z) (Set.mem_univ _)).comp (analyticAt_id : AnalyticAt ℂ (fun s : ℂ => s) z).neg
      simpa only [Function.comp_def, id_eq, neg_neg] using h
    have heps : Differentiable ℂ (epsilon T χ ψ μ.measure) :=
      epsilonAt_differentiable T (uniformizerUnit T) χ ψ.toAddChar μ.measure
        (T.multiplicativeConductor χ) (T.additiveConductor ψ)
    have hL : MeromorphicOn (lFactor T χ) Set.univ :=
      (lFactorAt_meromorphicNFOn T (uniformizerUnit T) χ
        (T.multiplicativeConductor χ)).meromorphicOn
    have hshift : ∀ z : ℂ, AnalyticAt ℂ (fun s => 1 + s) z := fun _ =>
      analyticAt_const.add analyticAt_id
    refine ⟨?_, ?_, ?_⟩
    · intro z _
      have h := (hL _ (Set.mem_univ (1 + z))).comp_analyticAt (hshift z)
      exact ((heps.analyticAt z).meromorphicAt.mul h).mul (hreg z).meromorphicAt
    · have h := (regular_right T χ hχ (1 + 0) (by simp)).1.comp (hshift 0)
      exact ((heps.analyticAt 0).mul h).mul (hreg 0)
    · intro z
      filter_upwards [euler_punctured T χ hχ z] with s hs
      exact congrFun (normalizedR_agrees T χ ψ μ s hs (f s)) g
  · intro s _
    exact realizes_smul (hJ.2.1 s) (epsilon T χ ψ μ.measure s * lFactor T χ (1 + s))
  · intro heq f hf
    obtain ⟨hL, _, hΩ⟩ := strip 0 (by simp) (by simp)
    simpa only [heq, sub_zero, add_zero, div_self (by simpa using hL : lFactor T χ 1 ≠ 0),
      one_mul] using hΩ f hf

end Langlands.Endoscopy.SL2
