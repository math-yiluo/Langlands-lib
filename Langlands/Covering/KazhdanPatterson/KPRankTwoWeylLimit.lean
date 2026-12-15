import Langlands.Covering.KazhdanPatterson.KPRankTwoPoleRemainder
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Filter Complex
open scoped _root_.Topology Real

/-- The two opposite Weyl terms with denominator `± i t` and truncation parameter `r`. -/
def weylQuotient (r t : ℝ) (a b : ℂ) : ℂ :=
  (exp (r * I * t) * a - exp (-(r * I * t)) * b) / (I * t)

private theorem residue_zero {J N : ℝ → ℂ} {ε : ℝ}
    (hJ : ContinuousAt J 0) (hN : ContinuousAt N 0)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖J t - N t / (I * t)‖ ≤ ε) : N 0 = 0 := by
  have hc : ContinuousAt (fun t : ℝ => I * t) 0 := by fun_prop
  have hle : ‖I * ((0 : ℝ) : ℂ) * J 0 - N 0‖ ≤ ‖I * ((0 : ℝ) : ℂ)‖ * ε := by
    refine le_of_tendsto_of_tendsto (b := 𝓝[≠] (0 : ℝ)) ((hc.mul hJ).sub hN).norm.continuousWithinAt
      (hc.norm.mul continuousAt_const).continuousWithinAt ?_
    filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
    change t ≠ 0 at ht0
    have hm := mul_le_mul_of_nonneg_left ht (norm_nonneg (I * (t : ℂ)))
    rw [← norm_mul, mul_sub, mul_div_cancel₀ _ (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht0))] at hm
    exact hm
  simpa using hle

private theorem limit_quotient {N : ℝ → ℂ} {d : ℂ} (hn : N 0 = 0) (hd : HasDerivAt N d 0) :
    Tendsto (fun t : ℝ => N t / (I * t)) (𝓝[≠] 0) (𝓝 (d / I)) := by
  refine (hd.tendsto_slope.div_const I).congr' (Eventually.of_forall fun t => ?_)
  simp only [slope_def_module, sub_zero, hn, real_smul, ofReal_inv, div_eq_mul_inv, mul_inv_rev]
  ring

/-- A bounded error forces cancellation of the simple pole. The same bound holds
for the diagonal value after differentiation of the numerator. -/
theorem weylQuotient_limit_bound {J a b : ℝ → ℂ} {a' b' : ℂ} {ε r : ℝ}
    (hJ : ContinuousAt J 0) (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖J t - weylQuotient r t (a t) (b t)‖ ≤ ε) :
    a 0 = b 0 ∧ ‖J 0 - (2 * r * a 0 + (a' - b') / I)‖ ≤ ε := by
  let N := fun t : ℝ => exp (r * I * t) * a t - exp (-(r * I * t)) * b t
  have ht : HasDerivAt (fun t : ℝ => r * I * t) (r * I) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (r * I))
  have hd : HasDerivAt N (r * I * a 0 + a' - (-(r * I) * b 0 + b')) 0 := by
    simpa [N] using! (ht.cexp.mul ha).sub (ht.neg.cexp.mul hb)
  have hn : N 0 = 0 := residue_zero hJ hd.continuousAt h
  have he : a 0 = b 0 := by simpa [N, sub_eq_zero] using hn
  have ht' := limit_quotient hn hd
  rw [show (r * I * a 0 + a' - (-(r * I) * b 0 + b')) / I = 2 * r * a 0 + (a' - b') / I by
    rw [he]; field_simp; ring] at ht'
  exact ⟨he, le_of_tendsto ((hJ.continuousWithinAt.tendsto.sub ht').norm) h⟩

/-- A uniform off-wall estimate on a square. The four coefficients carry the signs
`++`, `--`, `+-`, `-+`, in that order. -/
def WeylEstimate (L r ε : ℝ) (J a b c d : ℝ → ℝ → ℂ) : Prop :=
  ∀ x y, |x| ≤ L → |y| ≤ L → x - y ≠ 0 → x + y ≠ 0 →
    ‖J x y - (weylQuotient r (x - y) (a x y) (b x y) +
      weylQuotient r (x + y) (c x y) (d x y))‖ ≤ ε

variable {J a b c d : ℝ → ℝ → ℂ} {L r ε s : ℝ}

private theorem weylQuotient_twice (r s : ℝ) (f g : ℝ → ℂ) :
    weylQuotient r (s + s) (f s) (g s) = π * pairedPole f g (r / π) s := by
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : (r : ℂ) * I * (↑s + ↑s) = 2 * π * I * ↑(r / π) * s := by
    rw [ofReal_div]; field_simp; ring
  unfold weylQuotient pairedPole
  rw [ofReal_add, he, show I * ((s : ℂ) + s) = (2 * π * I * s) / π by field_simp; ring,
    div_div_eq_mul_div, mul_comm _ (π : ℂ), mul_div_assoc]

/-- On the nonzero diagonal the two like-sign terms yield a linear term and a derivative,
while the opposite signs yield the paired pole in the Fourier normalization. -/
theorem WeylEstimate.diagonal (h : WeylEstimate L r ε J a b c d) (hs : |s| < L) (h0 : s ≠ 0)
    (hJ : ContinuousAt (fun x => J x s) s)
    (ha : DifferentiableAt ℝ (fun x => a x s) s) (hb : DifferentiableAt ℝ (fun x => b x s) s)
    (hc : ContinuousAt (fun x => c x s) s) (hd : ContinuousAt (fun x => d x s) s) :
    a s s = b s s ∧
    ‖J s s - (2 * r * a s s + (deriv (fun x => a x s) s - deriv (fun x => b x s) s) / I +
      π * pairedPole (fun x => c x x) (fun x => d x x) (r / π) s)‖ ≤ ε := by
  have ht : HasDerivAt (fun t => s + t) 1 (0 : ℝ) := (hasDerivAt_id' _).const_add s
  have htr {f : ℝ → ℂ} (hf : ContinuousAt f s) : ContinuousAt (fun t => f (s + t)) 0 :=
    (show ContinuousAt f (s + 0) by simpa using hf).comp ht.continuousAt
  have hder {f : ℝ → ℂ} (hf : DifferentiableAt ℝ f s) :
      HasDerivAt (fun t => f (s + t)) (deriv f s) 0 := by
    have hu : HasDerivAt f (deriv f s) (s + 0) := by simpa using hf.hasDerivAt
    simpa using! hu.scomp (0 : ℝ) ht
  have hn : s + 0 + s ≠ 0 := by simp [h0]
  let C := fun t => weylQuotient r (s + t + s) (c (s + t) s) (d (s + t) s)
  have hcont : ContinuousAt C 0 := by
    have hu := htr hc
    have hv := htr hd
    have hw : I * ((↑(s + 0 + s)) : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hn)
    unfold C weylQuotient
    have hk : ContinuousAt (fun t : ℝ => (↑(s + t + s) : ℂ)) 0 :=
      continuous_ofReal.continuousAt.comp (ht.continuousAt.add continuousAt_const)
    have hf := hk.const_mul ((r : ℂ) * I)
    exact ((hf.cexp.mul hu).sub (hf.neg.cexp.mul hv)).div (hk.const_mul I) hw
  have hest : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖J (s + t) s - C t - weylQuotient r t (a (s + t) s) (b (s + t) s)‖ ≤ ε := by
    have hlt := ht.continuousAt.abs.eventually (gt_mem_nhds (show |s + 0| < L by simpa using hs))
    have hne := (ht.continuousAt.add continuousAt_const).eventually (isOpen_ne.mem_nhds hn)
    filter_upwards [self_mem_nhdsWithin, hlt.filter_mono nhdsWithin_le_nhds,
      hne.filter_mono nhdsWithin_le_nhds] with t ht0 htL hne'
    change t ≠ 0 at ht0
    have hh := h (s + t) s (le_of_lt htL) hs.le (by simpa using ht0) hne'
    rw [add_sub_cancel_left, add_comm (weylQuotient ..) (weylQuotient ..), ← sub_sub] at hh
    exact hh
  have hi := weylQuotient_limit_bound ((htr hJ).sub hcont) (hder ha) (hder hb) hest
  rw [← weylQuotient_twice, add_comm _ (weylQuotient ..), ← sub_sub]
  simpa only [C, Pi.sub_apply, add_zero] using hi

private theorem sum_residue {J a b c d : ℝ → ℂ}
    (hJ : ContinuousAt J 0) (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (hc : ContinuousAt c 0) (hd : ContinuousAt d 0)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖J t - (weylQuotient r t (a t) (b t) +
      weylQuotient r t (c t) (d t))‖ ≤ ε) : a 0 - b 0 + (c 0 - d 0) = 0 := by
  let N := fun t : ℝ => exp (r * I * t) * a t - exp (-(r * I * t)) * b t +
    (exp (r * I * t) * c t - exp (-(r * I * t)) * d t)
  have hn : ContinuousAt N 0 := by
    have ht : ContinuousAt (fun t : ℝ => r * I * t) 0 := by fun_prop
    exact ((ht.cexp.mul ha).sub (ht.neg.cexp.mul hb)).add ((ht.cexp.mul hc).sub (ht.neg.cexp.mul hd))
  have hz : N 0 = 0 := residue_zero (ε := ε) hJ hn (by simpa only [N, add_div, weylQuotient] using h)
  simpa [N] using hz

/-- The off-wall estimate forces agreement of the two pole numerators at the origin.
Only continuity along the coordinate axes is needed. -/
theorem WeylEstimate.origin (h : WeylEstimate L r ε J a b c d) (hL : 0 < L)
    (hJ : ContinuousAt (fun t => J t 0) 0 ∧ ContinuousAt (J 0) 0)
    (ha : ContinuousAt (fun t => a t 0) 0 ∧ ContinuousAt (a 0) 0)
    (hb : ContinuousAt (fun t => b t 0) 0 ∧ ContinuousAt (b 0) 0)
    (hc : ContinuousAt (fun t => c t 0) 0 ∧ ContinuousAt (c 0) 0)
    (hd : ContinuousAt (fun t => d t 0) 0 ∧ ContinuousAt (d 0) 0) :
    a 0 0 = b 0 0 ∧ c 0 0 = d 0 0 := by
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < L :=
    (continuousAt_id.abs.eventually (gt_mem_nhds (by simpa using hL))).filter_mono nhdsWithin_le_nhds
  have hz : |(0 : ℝ)| ≤ L := by simpa using hL.le
  have hx := sum_residue (ε := ε) (r := r) hJ.1 ha.1 hb.1 hc.1 hd.1 (by
    filter_upwards [he, self_mem_nhdsWithin] with t ht ht0
    change t ≠ 0 at ht0
    simpa using h t 0 ht.le hz (by simpa) (by simpa))
  have hy := sum_residue (ε := ε) (r := r) hJ.2 hb.2 ha.2 hc.2 hd.2 (by
    filter_upwards [he, self_mem_nhdsWithin] with t ht ht0
    change t ≠ 0 at ht0
    have hs : weylQuotient r (-t) (a 0 t) (b 0 t) = weylQuotient r t (b 0 t) (a 0 t) := by
      simp only [weylQuotient, ofReal_neg, mul_neg, neg_neg, div_neg, ← neg_div, neg_sub]
    simpa only [zero_sub, zero_add, hs] using h 0 t hz ht.le (by simpa) (by simpa))
  constructor
  · linear_combination (hx - hy) / 2
  · linear_combination (hx + hy) / 2

end Langlands.KazhdanPatterson.RankTwoMoments
