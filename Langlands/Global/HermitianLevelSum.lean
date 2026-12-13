import Langlands.Global.HermitianRealModulation
import Langlands.Global.HermitianHyperbolicIntegral

/-! # Modulated sums over rational levels of a Hermitian form -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Module Set Filter Topology
open Langlands.Shimura

namespace Langlands.Global.WeilSiegel

variable {I V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousSMul ℝ V] (e : I → V) (w : I → ℂ)

/-- The levels with nonzero finite weight are locally finite at infinity. -/
def HasFiniteLevelSupport : Prop :=
  ∀ K : Set V, IsCompact K → {i | e i ∈ K ∧ w i ≠ 0}.Finite

omit [AddCommGroup V] [Module ℝ V] [ContinuousSMul ℝ V] in
/-- Compact support in a complementary factor gives local finiteness when
the simultaneous image is closed and discrete. -/
theorem hasFiniteLevelSupport_of_compact {Y : Type*} [TopologicalSpace Y]
    (p : I → Y) (hinj : Function.Injective e)
    (hd : IsDiscrete (range fun i => (e i, p i)))
    (hcl : IsClosed (range fun i => (e i, p i)))
    {L : Set Y} (hL : IsCompact L) (hw : ∀ i, w i ≠ 0 → p i ∈ L) :
    HasFiniteLevelSupport e w := by
  intro K hK
  let f : I → V × Y := fun i => (e i, p i)
  have hf : Function.Injective f := fun _ _ h => hinj (congrArg Prod.fst h)
  have hfin : ((K ×ˢ L) ∩ range f).Finite :=
    ((hK.prod hL).inter_right hcl).finite (hd.mono inter_subset_right)
  exact (hfin.preimage hf.injOn).subset fun i hi => ⟨⟨hi.1, hw i hi.2⟩, i, rfl⟩

/-- Multiplication by a dilated compact level test makes the coefficient
family finitely supported. -/
theorem HasFiniteLevelSupport.finite_dilate (h : HasFiniteLevelSupport e w)
    {κ : V → ℂ} (hκ : HasCompactSupport κ) {r : ℝ} (hr : r ≠ 0) :
    (Function.support fun i => w i * κ (r • e i)).Finite := by
  have hk := hκ.comp_smul hr
  refine (h _ hk).subset fun i hi => ?_
  have hh := mul_ne_zero_iff.mp hi
  exact ⟨subset_tsupport _ hh.2, hh.1⟩

/-- Real modulations of a level test at the squared dilation scale. -/
def levelSum (κ : V → ℂ) (t : ℝ) (a : Dual ℝ V) : ℂ :=
  fiberSeries (realModulation ∘ e) (fun i => w i * κ (t ^ 2 • e i)) a

variable [Countable I]

/-- Any uniform decay for the modulated sums forces all the weights to vanish
if the test detects the zero level. -/
theorem weight_eq_zero_of_levelSum (he : Function.Injective e)
    (hw : HasFiniteLevelSupport e w) {κ : V → ℂ} (hκ : HasCompactSupport κ)
    (hc : ContinuousAt κ 0) (h0 : κ 0 ≠ 0) {n : ℕ} (hn : 0 < n)
    {M : ℝ} (hM : ∀ t : ℝ, 0 < t → ∀ a, ‖levelSum e w κ t a‖ ≤ t ^ n * M) (i : I) :
    w i = 0 := by
  have ht := nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := 0)
  have hl : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := ht
  have hv : Tendsto (fun t : ℝ => t ^ 2 • e i) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hl.pow 2).smul_const (e i)
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖w i * κ (t ^ 2 • e i)‖ ≤ t ^ n * M := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hs := hw.finite_dilate e w hκ (pow_ne_zero 2 ht.ne')
    exact norm_coeff_le_of_realModulation e he _
      (summable_of_ne_finset_zero (s := hs.toFinset) (fun b hb => by
        simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_ne_iff, norm_eq_zero] using hb)) i (hM t ht)
  have hlim : Tendsto (fun t : ℝ => t ^ n * M) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow hn.ne'] using (hl.pow n).mul_const M
  have hle := le_of_tendsto_of_tendsto ((hc.tendsto.comp hv).const_mul (w i)).norm hlim hbound
  exact (mul_eq_zero.mp (norm_le_zero_iff.mp hle)).resolve_right h0

section Hyperbolic

variable {B E W : Type*} [Ring B] [Algebra ℝ B] [MeasurableSpace Bˣ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  (σ : AlgebraInvolution ℝ B) (q : E → B) (j : W →ₗ[ℝ] B)
  (dx : Measure E) (dw : Measure W) (dy : Measure Bˣ)
  (ι : I → B) (f : E → Bˣ → B → ℂ) (κ : B → ℂ)

/-- The weighted integrals of one dilated test over all levels, modulated by a
real functional. The power is half the ambient dimension in the unitary case. -/
def chartLevelSum (p : ℕ) (t : ℝˣ) (a : Dual ℝ B) : ℂ :=
  fiberSeries (realModulation ∘ ι) (fun b => w b * σ.hyperbolicChartIntegral q j dx dw dy (ι b)
    (fun x y z => (t : ℝ) ^ p • (κ (σ.hyperbolicValue q ((t : ℝ) • x) (t • y) ((t : ℝ) • z)) *
      f ((t : ℝ) • x) (t • y) (σ.hyperbolicSkew (t • y) ((t : ℝ) • z))))) a

variable [BorelSpace E] [FiniteDimensional ℝ E] [dx.IsAddHaarMeasure]
  [BorelSpace W] [FiniteDimensional ℝ W] [dw.IsAddHaarMeasure]
  [MeasurableMul Bˣ] [dy.IsMulLeftInvariant]
  [TopologicalSpace B] [ContinuousSMul ℝ B]

omit [Countable I] [TopologicalSpace B] [ContinuousSMul ℝ B] in
theorem smul_chartLevelSum {n d : ℕ} (hE : finrank ℝ E = 2 * n) (hW : finrank ℝ W = d)
    (hq : ∀ x, σ (q x) = q x) (hj : ∀ u, σ (j u) = -j u)
    (hquad : ∀ (r : ℝ) x, q (r • x) = r ^ 2 • q x) (hι : ∀ b, σ (ι b) = ι b)
    (hf : (∫ x, ∫ u, ∫ y, f x y (j u) ∂dy ∂dw ∂dx) = 1)
    (t : ℝˣ) (ht : 0 < (t : ℝ)) (a : Dual ℝ B) :
    (t : ℝ) ^ n • chartLevelSum w σ q j dx dw dy ι f κ (n + 2 * d) t a =
      levelSum ι w κ (t : ℝ) a := by
  unfold chartLevelSum levelSum fiberSeries
  rw [Complex.real_smul, ← tsum_mul_left]
  refine tsum_congr fun b => ?_
  rw [← mul_assoc, mul_left_comm]
  let φ : E → Bˣ → B → ℂ := fun x y z => κ (σ.hyperbolicValue q x y z) * f x y (σ.hyperbolicSkew y z)
  have hs := σ.hyperbolicChartIntegral_normalized q j dx dw dy hE hW t ht (hquad _) (ι b) φ
  rw [Complex.real_smul] at hs
  have hk := σ.hyperbolicChartIntegral_test q j dx dw dy hq hj ((t : ℝ) ^ 2 • ι b)
    (by rw [AlgebraInvolution.apply_smul, hι]) f κ
  rw [hf, mul_one] at hk
  exact congrArg (fun z => w b * z * (realModulation (ι b) a : ℂ)) (hs.trans hk)

/-- A uniform modulation bound on normalized chart integrals determines
every locally finite level weight. -/
theorem weight_eq_zero_of_chartLevelSum {n d : ℕ} (hE : finrank ℝ E = 2 * n) (hn : 0 < n)
    (hW : finrank ℝ W = d) (hq : ∀ x, σ (q x) = q x) (hj : ∀ u, σ (j u) = -j u)
    (hquad : ∀ (r : ℝ) x, q (r • x) = r ^ 2 • q x) (hι : ∀ b, σ (ι b) = ι b)
    (hf : (∫ x, ∫ u, ∫ y, f x y (j u) ∂dy ∂dw ∂dx) = 1)
    (he : Function.Injective ι) (hw : HasFiniteLevelSupport ι w)
    (hκ : HasCompactSupport κ) (hc : ContinuousAt κ 0) (h0 : κ 0 ≠ 0)
    {M : ℝ} (hM : ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ a,
      ‖chartLevelSum w σ q j dx dw dy ι f κ (n + 2 * d) t a‖ ≤ M) (b : I) : w b = 0 := by
  refine weight_eq_zero_of_levelSum ι w he hw hκ hc h0 hn (M := M) ?_ b
  intro r hr a
  let t := Units.mk0 r hr.ne'
  have hh := smul_chartLevelSum w σ q j dx dw dy ι f κ hE hW hq hj hquad hι hf t hr a
  change ‖levelSum ι w κ (t : ℝ) a‖ ≤ (t : ℝ) ^ n * M
  rw [← hh, norm_smul, Real.norm_of_nonneg (pow_nonneg (show 0 ≤ (t : ℝ) from hr.le) n)]
  exact mul_le_mul_of_nonneg_left (hM t hr a) (pow_nonneg hr.le _)

end Hyperbolic

end Langlands.Global.WeilSiegel
