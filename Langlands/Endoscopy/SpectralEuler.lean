import Langlands.Endoscopy.ArthurGamma
import Langlands.LocalFactor.UnitaryGamma

/-! # Euler reciprocals for modified gamma factors without a unitarity hypothesis -/

noncomputable section
open Filter Topology Langlands.LocalFactor
namespace Langlands.Endoscopy.LocalFactor

universe u v
variable {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (A : Module.End ℂ V) (q : ℝ) (hq : 1 < q)

/-- The Euler denominator is entire and not identically zero even for a general
endomorphism. Its inverse is interpreted by its punctured germs. -/
def spectralReciprocal : ReciprocalEntire where
  denominator := spectralDenominator A q (zero_lt_one.trans hq)
  entire := fun z => (analyticAt_spectralDenominator A q _ z).differentiableAt
  nonzero := by
    have hp : ContinuousAt (fun x : ℂ => (eulerPolynomial A).eval x) 0 := by
      simpa [Polynomial.aeval_def] using ((show AnalyticAt ℂ id (0 : ℂ) from
        analyticAt_id).aeval_polynomial (eulerPolynomial A)).continuousAt
    have hn : (eulerPolynomial A).eval 0 ≠ 0 := by simp
    obtain ⟨x, hx, hx0⟩ := ((hp.eventually_ne hn).filter_mono
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)) |>.and self_mem_nhdsWithin).exists
    have hlog : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
    refine ⟨-(Complex.log x / Real.log q), ?_⟩
    change (eulerPolynomial A).eval (Complex.exp (- -(Complex.log x / Real.log q) * Real.log q)) ≠ 0
    rwa [neg_neg, div_mul_cancel₀ _ hlog, Complex.exp_log (show x ≠ 0 from hx0)]

/-- A representative of the L-factor. Its value at a pole has no significance. -/
def spectralL (s : ℂ) : ℂ := ((spectralReciprocal A q hq).denominator s)⁻¹

theorem spectralL_regular (s : SpectralRegularPoint A q (zero_lt_one.trans hq)) :
    spectralL A q hq s.val = (spectralFactorValue A q (zero_lt_one.trans hq) s : ℂ) := rfl

theorem shifted_meromorphic (a z : ℂ) :
    MeromorphicAt (fun s => spectralL A q hq (a + s)) z := by
  exact (((spectralReciprocal A q hq).entire.analyticAt (a + z)).comp
    (analyticAt_const.add analyticAt_id)).meromorphicAt.inv

theorem shifted_finiteOrder (a z : ℂ) :
    meromorphicOrderAt (fun s => spectralL A q hq (a + s)) z ≠ ⊤ := by
  apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (shifted_meromorphic A q hq a z)).mpr
  filter_upwards [((spectralReciprocal A q hq).shift a).denominator_eventually_ne_zero z] with s hs
  exact inv_ne_zero (by simpa only [ReciprocalEntire.denominator_shift, add_comm s a] using hs)

theorem spectral_reflection :
    ExtendsAtZero (fun s => spectralL A q hq (1 + s) / spectralL A q hq (1 - s))
      ((-1 : ℂ) ^ (meromorphicOrderAt (fun s => spectralL A q hq (1 + s)) 0).untop₀) := by
  simpa only [sub_eq_add_neg] using reflection (shifted_meromorphic A q hq 1 0)
    (shifted_finiteOrder A q hq 1 0)

theorem ordinaryGamma_spectralL {W : Type v} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (B : Module.End ℂ W) (ε : ℂ → ℂ) :
    ordinaryGamma (spectralL A q hq) (spectralL B q hq) ε =
      operatorSpectralGamma A B q (zero_lt_one.trans hq) ε := by
  funext s
  simp only [ordinaryGamma, spectralL, spectralReciprocal, operatorSpectralGamma, div_eq_mul_inv,
    inv_inv, mul_right_comm]

theorem ordinaryGamma_eventually_ne_zero {W : Type v} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (B : Module.End ℂ W) {ε : ℂ → ℂ}
    (he : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ε s ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ordinaryGamma (spectralL A q hq) (spectralL B q hq) ε s ≠ 0 := by
  have ht : Tendsto (fun s : ℂ => 1 - s) (𝓝[≠] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub
        (show Tendsto (fun s : ℂ => s) (𝓝[≠] 0) (𝓝 0) from
          tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 1 - s ≠ 1
      simpa using (show s ≠ 0 from hs)
  filter_upwards [he, (spectralReciprocal A q hq).denominator_eventually_ne_zero 0,
    ht.eventually ((spectralReciprocal B q hq).denominator_eventually_ne_zero 1)] with s h hA hB
  exact div_ne_zero (mul_ne_zero h (inv_ne_zero hB)) (inv_ne_zero hA)

variable {G : Type v} [Group G] {ν : G →* ℂˣ}
  (ρ : WeilDeligneRepresentation.{0, v, u} ℂ G ν) (I : Subgroup G) [I.Normal] (Φ : G)

/-- Use the operator on the inertia invariants in the kernel of monodromy. -/
def weilDeligneL : ℂ → ℂ := spectralL (WeilDeligne.kernelOperator ρ I Φ) q hq

theorem ordinaryGamma_weilDeligneL (ε : ℂ → ℂ) :
    ordinaryGamma (weilDeligneL q hq ρ I Φ)
      (weilDeligneL q hq (WeilDeligneRepresentation.dual ρ) I Φ) ε =
      WeilDeligne.spectralGammaExpression ρ I Φ q (zero_lt_one.trans hq) ε :=
  ordinaryGamma_spectralL _ q hq _ ε

end Langlands.Endoscopy.LocalFactor
