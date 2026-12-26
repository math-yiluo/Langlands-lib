import Langlands.Stabilization.Local.WeightedReal.PolynomialLogIntegral
import Langlands.Stabilization.Local.WeightedReal.RealPolynomialSublevelProof
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Integrability and continuity of products of real logarithmic weights -/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

section Series

variable {E Y : Type*} [TopologicalSpace Y] [MeasurableSpace E]

private theorem integrate_differences {μ : Measure E} (f : ℕ → E → ℂ) (g : E → ℂ)
    (hf : ∀ n, Integrable (f n) μ)
    (he : ∀ x, ∀ᶠ n in atTop, f n x = g x)
    (hs : Summable fun n => ∫ x, ‖f (n + 1) x - f n x‖ ∂μ) :
    Integrable g μ ∧ (∫ x, g x ∂μ) = (∫ x, f 0 x ∂μ) +
      ∑' n, ∫ x, f (n + 1) x - f n x ∂μ := by
  let u (n : ℕ) (x : E) := f (n+1) x - f n x
  have hu (n : ℕ) : Integrable (u n) μ := (hf _).sub (hf _)
  have hg : AEStronglyMeasurable g μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).1)
    exact Eventually.of_forall fun x => tendsto_const_nhds.congr' ((he x).mono fun _ h => h.symm)
  have heq : (fun x => ∑' n, u n x) = (fun x => g x - f 0 x) := by
    funext x
    obtain ⟨m, hm⟩ := eventually_atTop.mp (he x)
    rw [tsum_eq_sum (s := Finset.range m)]
    · exact (Finset.sum_range_sub (fun n => f n x) m).trans (by rw [hm m le_rfl])
    · intro n hn
      have h := le_of_not_gt (mt Finset.mem_range.mpr hn)
      simp only [u, hm n h, hm (n+1) (by omega), sub_self]
  have hint : Integrable (fun x => ∑' n, u n x) μ := by
    refine ⟨by rw [heq]; exact hg.sub (hf 0).1, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (lintegral_mono (fun x => enorm_tsum_le_tsum_enorm)) ?_
    rw [lintegral_tsum (fun n => (hu n).aestronglyMeasurable.enorm)]
    have hnorm (n : ℕ) : (∫⁻ x, ‖u n x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, ‖u n x‖ ∂μ) := by
      rw [integral_norm_eq_lintegral_enorm (hu n).1, ENNReal.ofReal_toReal]
      exact ((hasFiniteIntegral_iff_enorm.mp (hu n).2)).ne
    simp_rw [hnorm]
    exact hs.tsum_ofReal_lt_top
  have he' : g = fun x => f 0 x + ∑' n, u n x := by
    funext x
    have h : (∑' n, u n x) = g x - f 0 x := congrFun heq x
    rw [h, add_comm, sub_add_cancel]
  rw [he']
  refine ⟨(hf 0).add hint, ?_⟩
  rw [integral_add (hf 0) hint, ← integral_tsum_of_summable_integral_norm hu hs]

variable [TopologicalSpace E]

omit [MeasurableSpace E] in
private theorem uniform_near {F : Type*} [NormedAddCommGroup F] {K : Set E}
    (hK : IsCompact K) (y : Y) (a : Y → E → F) (ha : Continuous (Function.uncurry a)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ z in 𝓝 y, ∀ x ∈ K, ‖a z x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (ha.comp (continuous_const.prodMk continuous_id : Continuous fun x : E => (y,x))).continuousOn
  have hsub : {y} ×ˢ K ⊆ {z | ‖Function.uncurry a z‖ < |M| + 1} := by
    rintro ⟨z,x⟩ ⟨hz, hx⟩
    change z = y at hz
    subst z
    exact lt_of_le_of_lt ((hM x hx).trans (le_abs_self _)) (lt_add_one _)
  obtain ⟨U, W, ho, _, hy, hw, h⟩ := generalized_tube_lemma isCompact_singleton hK
    (isOpen_lt ha.norm continuous_const) hsub
  refine ⟨|M| + 1, by positivity, ?_⟩
  filter_upwards [ho.mem_nhds (hy (mem_singleton y))] with z hz x hx
  exact le_of_lt (h (show (z, x) ∈ U ×ˢ W from ⟨hz, hw hx⟩))

variable [T2Space E] [BorelSpace E]

private theorem continuous_integral_compact (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {K B : Set E} (hK : IsCompact K) (hs : B ⊆ K)
    (a : Y → E → ℂ) (ha : Continuous (Function.uncurry a)) :
    Continuous (fun y => ∫ x in B, a y x ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hc (z : Y) : Continuous (a z) :=
    ha.comp (continuous_const.prodMk continuous_id : Continuous fun x : E => (z,x))
  have hi (z : Y) : IntegrableOn (a z) B μ :=
    ((hc z).continuousOn.integrableOn_compact hK).mono_set hs
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let r := ε / (μ.real B + 1)
  have hr : 0 < r := div_pos hε (by positivity)
  have hsub : {y} ×ˢ K ⊆ {w : Y × E | ‖Function.uncurry a w - a y w.2‖ < r} := by
    rintro ⟨z,x⟩ ⟨hz, _⟩
    change z = y at hz
    subst z
    simpa using hr
  obtain ⟨U, W, ho, _, hy, hw, h⟩ := generalized_tube_lemma isCompact_singleton hK
    (isOpen_lt (ha.sub ((hc y).comp continuous_snd)).norm continuous_const) hsub
  filter_upwards [ho.mem_nhds (hy (mem_singleton y))] with z hz
  rw [dist_eq_norm, ← integral_sub (hi z) (hi y)]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const (C := r)
    ((measure_mono hs).trans_lt hK.measure_lt_top) ?_) ?_
  · intro x hx
    exact le_of_lt (h (show (z, x) ∈ U ×ˢ W from ⟨hz, hw (hs hx)⟩))
  · calc
      _ < r * (μ.real B + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hr
      _ = ε := div_mul_cancel₀ _ (by positivity)

private theorem continuous_integral_series (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {K B : Set E} (hK : IsCompact K) (hsub : B ⊆ K)
    (y : Y) (f : ℕ → Y → E → ℂ) (g : Y → E → ℂ)
    (hf : ∀ n, Continuous (Function.uncurry (f n)))
    (he : ∀ z x, ∀ᶠ n in atTop, f n z x = g z x)
    {u : ℕ → ℝ} (hu : Summable u)
    (hb : ∀ᶠ z in 𝓝 y, ∀ n, (∫ x in B, ‖f (n+1) z x - f n z x‖ ∂μ) ≤ u n) :
    IntegrableOn (g y) B μ ∧ ContinuousAt (fun z => ∫ x in B, g z x ∂μ) y := by
  let s := {z | ∀ n, (∫ x in B, ‖f (n+1) z x - f n z x‖ ∂μ) ≤ u n}
  let T (n : ℕ) (z : Y) := ∫ x in B, f (n+1) z x - f n z x ∂μ
  have ht (n : ℕ) : Continuous (T n) := continuous_integral_compact μ hK hsub
    (fun z x => f (n+1) z x - f n z x) ((hf _).sub (hf _))
  have hI (n : ℕ) (z : Y) : IntegrableOn (f n z) B μ := by
    have hc : Continuous (f n z) := (hf n).comp
      (continuous_const.prodMk continuous_id : Continuous fun x : E => (z,x))
    exact (hc.continuousOn.integrableOn_compact hK).mono_set hsub
  have h (z : Y) (hz : z ∈ s) := integrate_differences (μ := μ.restrict B)
    (fun n => f n z) (g z) (fun n => hI n z) (he z)
    (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hz hu)
  have hT : ContinuousOn (fun z => ∑' n, T n z) s :=
    continuousOn_tsum (fun n => (ht n).continuousOn) hu fun n z hz =>
      (norm_integral_le_integral_norm _).trans (hz n)
  have hy : s ∈ 𝓝 y := hb
  refine ⟨(h y (mem_of_mem_nhds hy)).1, ?_⟩
  refine ((continuous_integral_compact μ hK hsub _ (hf 0)).continuousAt.add
    (hT.continuousAt hy)).congr ?_
  filter_upwards [hy] with z hz
  exact (h z hz).2.symm

end Series

/-! A continuous regularization which agrees with the convention `Real.log 0 = 0`. -/

private def regLog (r t : ℝ) : ℝ :=
  Real.log (max r t) * min 1 (t / r)

private theorem regLog_cont {r : ℝ} (hr : 0 < r) : Continuous (regLog r) := by
  exact ((continuous_const.max continuous_id).log
    (fun t => (hr.trans_le (le_max_left r t)).ne')).mul
      (continuous_const.min (continuous_id.div_const r))

private theorem regLog_eq {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) :
    regLog r t = Real.log t := by
  rw [regLog, max_eq_right ht, min_eq_left ((one_le_div hr).2 ht), mul_one]

private def radius (δ : ℝ) (d n : ℕ) : ℝ := δ / ((2 : ℝ) ^ (d+1)) ^ n

private theorem radius_pos {δ : ℝ} (hδ : 0 < δ) (d n : ℕ) : 0 < radius δ d n := by
  unfold radius
  positivity

private theorem radius_anti (δ : ℝ) (hδ : 0 < δ) (d n : ℕ) :
    radius δ d (n+1) ≤ radius δ d n := by
  apply div_le_div_of_nonneg_left hδ.le (by positivity)
  exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.le_succ n)

private theorem regLog_eventually {δ : ℝ} (hδ : 0 < δ) (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n in atTop, regLog (radius δ d n) t = Real.log t := by
  rcases ht.eq_or_lt with ht|ht
  · subst t
    simp [regLog]
  have h : Tendsto (radius δ d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero d)))
  filter_upwards [h.eventually (gt_mem_nhds ht)] with n hn
  exact regLog_eq (radius_pos hδ d n) (le_of_lt hn)

private def logBound (δ M : ℝ) (d : ℕ) :=
  |Real.log δ| + |Real.log ((2 : ℝ) ^ (d+1))| + |Real.log M|

private theorem regLog_bound {δ M : ℝ} (hδ : 0 < δ) (d n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (htM : t ≤ M) :
    |regLog (radius δ d n) t| ≤ logBound δ M d * (n + 1 : ℝ) := by
  have hr := radius_pos hδ d n
  have hlog : |Real.log (radius δ d n)| ≤ logBound δ M d * (n + 1 : ℝ) := by
    rw [radius, Real.log_div hδ.ne' (by positivity), Real.log_pow]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    unfold logBound
    nlinarith [abs_nonneg (Real.log M), abs_nonneg (Real.log ((2 : ℝ) ^ (d+1))),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg (Real.log δ)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg (Real.log M))]
  rw [regLog, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans ?_
  · rw [abs_of_nonneg (le_min zero_le_one (div_nonneg ht hr.le))]
    exact min_le_left _ _
  rcases le_total t (radius δ d n) with h|h
  · rwa [max_eq_left h]
  rw [max_eq_right h, abs_le]
  refine ⟨(abs_le.mp hlog).1.trans (Real.log_le_log hr h),
    (Real.log_le_log (hr.trans_le h) htM).trans ((le_abs_self _).trans ?_)⟩
  unfold logBound
  exact (le_add_of_nonneg_left (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (by simp))

private theorem radius_sublevel {δ t s : ℝ} (d n : ℕ)
    (hs : ((d : ℝ) + 1) * 2 ^ d * δ ≤ s) (ht : 0 ≤ t) (h : t < radius δ d n) :
    ((d : ℝ) + 1) * (2 * (↑((2 : ℕ)^n) : ℝ)) ^ d * t < s := by
  have h' := (lt_div_iff₀ (by positivity : 0 < ((2 : ℝ)^(d+1))^n)).mp h
  rw [← pow_mul, Nat.mul_comm, pow_mul] at h'
  have h'' : t * ((2 : ℝ) ^ n) ^ d < δ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (Nat.le_succ d)) ht) h'
  push_cast
  rw [mul_pow]
  refine lt_of_eq_of_lt ?_ ((mul_lt_mul_of_pos_left h''
    (by positivity : (0 : ℝ) < (d+1 : ℝ) * 2^d)).trans_le hs)
  ring

private theorem integral_small_support {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {K B S : Set E} (hK : μ K < ∞) (hB : MeasurableSet B)
    (hBK : B ⊆ K) (hSK : S ⊆ K) (g : E → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ x ∈ K, ‖g x‖ ≤ A) (hs : ∀ x ∈ K, x ∉ S → g x = 0) :
    (∫ x in B, g x ∂μ) ≤ A * μ.real S := by
  have hfin := (measure_mono hSK).trans_lt hK
  have hle : μ.restrict B S ≤ μ S := Measure.restrict_le_self S
  have h : ∀ᵐ x ∂μ.restrict B, x ∉ S → g x = 0 := by
    filter_upwards [ae_restrict_mem hB] with x hx
    exact hs x (hBK hx)
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero h]
  exact (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const
    (hle.trans_lt hfin) (fun x hx => hg x (hSK hx))).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.ne hle) hA))

private theorem summable_bound (A C D : ℝ) (k : ℕ) :
    Summable fun n : ℕ => 2 * A * (D * (n + 2 : ℝ)) ^ k * (C / 2^n) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)^k * (1/2 : ℝ)^n) 2).mpr
    (summable_pow_mul_geometric_of_norm_lt_one (r := (1/2 : ℝ)) k
      (by norm_num : ‖(1/2 : ℝ)‖ < 1))
  refine (h.mul_left (8 * A * D^k * C)).congr fun n => ?_
  push_cast
  rw [pow_add, one_div, inv_pow, mul_pow]
  ring

section Products

variable {E Y ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]

private def approxWeight (r : ℝ) (p : ∀ i, E → F i) (x : E) : ℝ :=
  ∏ i, regLog r ‖p i x‖

private theorem approxWeight_bound {δ M : ℝ} (hδ : 0 < δ) (d n : ℕ)
    (p : ∀ i, E → F i) (x : E) (hp : ∀ i, ‖p i x‖ ≤ M) :
    |approxWeight (radius δ d n) p x| ≤ (logBound δ M d * (n + 1 : ℝ)) ^ Fintype.card ι := by
  unfold approxWeight
  rw [Finset.abs_prod]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => abs_nonneg (regLog (radius δ d n) ‖p i x‖))
    (fun i _ => regLog_bound hδ d n (norm_nonneg _) (hp i))

private theorem approxWeight_eq {δ : ℝ} (hδ : 0 < δ) (d : ℕ)
    (p : ∀ i, E → F i) (x : E) :
    ∀ᶠ n in atTop, approxWeight (radius δ d n) p x = polynomialLogWeight p x := by
  have he := eventually_all.mpr fun i => regLog_eventually hδ d (norm_nonneg (p i x))
  filter_upwards [he] with n hn
  exact Finset.prod_congr rfl fun i _ => hn i

variable [TopologicalSpace E] [TopologicalSpace Y]

private theorem approxWeight_cont {r : ℝ} (hr : 0 < r) (p : Y → ∀ i, E → F i)
    (hp : ∀ i, Continuous fun z : Y × E => p z.1 i z.2) :
    Continuous fun z : Y × E => approxWeight r (p z.1) z.2 := by
  exact continuous_finsetProd _ fun i _ => (regLog_cont hr).comp (hp i).norm

private theorem uniform_upper {K : Set E} (hK : IsCompact K) (y : Y)
    (p : Y → ∀ i, E → F i) (hp : ∀ i, Continuous fun z : Y × E => p z.1 i z.2) :
    ∃ M : ℝ, ∀ᶠ z in 𝓝 y, ∀ x ∈ K, ∀ i, ‖p z i x‖ ≤ M := by
  choose M hM hb using fun i => uniform_near hK y (fun z => p z i) (hp i)
  refine ⟨∑ i, M i, ?_⟩
  filter_upwards [eventually_all.mpr hb] with z hz
  intro x hx i
  exact (hz i x hx).trans (Finset.single_le_sum (f := M) (fun j _ => (hM j).le)
    (Finset.mem_univ i))

private theorem uniform_lower (y : Y) (p : Y → ∀ i, E → F i)
    (hp : ∀ i, Continuous fun z : Y × E => p z.1 i z.2)
    (w : ι → E) (hw : ∀ i, p y i (w i) ≠ 0) (L : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 y, ∀ i, L * δ ≤ ‖p z i (w i)‖ := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, L * δ < ‖p y i (w i)‖ := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous fun t : ℝ => L * t := continuous_const.mul continuous_id
    exact (hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).eventually
        (gt_mem_nhds (show L * 0 < ‖p y i (w i)‖ by simpa using hw i))
  obtain ⟨δ, hall, hδ⟩ := (h.and (eventually_mem_nhdsWithin)).exists
  refine ⟨δ, hδ, eventually_all.mpr fun i => ?_⟩
  have hc : Continuous fun z => ‖p z i (w i)‖ :=
    (hp i).norm.comp (continuous_id.prodMk continuous_const)
  exact (hc.continuousAt.eventually (lt_mem_nhds (hall i))).mono fun _ ha => le_of_lt ha

end Products

section Estimates

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

private def smallSet (K : Set E) (p : ∀ i, E → F i) (r : ℝ) :=
  {x ∈ K | ∃ i, ‖p i x‖ < r}

private theorem smallSet_measure (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E}
    (hK : IsCompact K) (w : ι → E) (d : ℕ) :
    ∃ C : ℝ, ∀ (p : ∀ i, E → F i), (∀ i, PolynomialOnLines d (p i)) →
      ∀ δ : ℝ, (∀ i, ((d : ℝ) + 1) * 2 ^ d * δ ≤ ‖p i (w i)‖) →
      ∀ n : ℕ, μ.real (smallSet K p (radius δ d n)) ≤ C / 2 ^ n := by
  choose C _hC hb using fun i =>
    realPolynomialSublevel E (F i) μ K {w i} hK isCompact_singleton d
  refine ⟨∑ i, C i, ?_⟩
  intro p hp δ hδ n
  let S (i : ι) := {x ∈ K | ((d : ℝ) + 1) * (2 * (↑((2 : ℕ)^n) : ℝ)) ^ d *
    ‖p i x‖ < ‖p i (w i)‖}
  have hs : smallSet K p (radius δ d n) ⊆ ⋃ i, S i := by
    rintro x ⟨hx, i, hi⟩
    exact mem_iUnion.mpr ⟨i, hx, radius_sublevel d n (hδ i) (norm_nonneg _) hi⟩
  have hSK : (⋃ i, S i) ⊆ K := iUnion_subset fun _ _ hx => hx.1
  refine (measureReal_mono hs ((measure_mono hSK).trans_lt hK.measure_lt_top).ne).trans
    ((measureReal_iUnion_fintype_le S).trans ?_)
  rw [le_div_iff₀' (by positivity), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := hb i (p i) (hp i) (w i) (mem_singleton _) (2^n) (by positivity)
  simpa only [S, Nat.cast_pow, Nat.cast_ofNat] using h

private def approxTerm (δ : ℝ) (d n : ℕ) (p : ∀ i, E → F i) (a : E → ℂ) (x : E) :=
  a x * (approxWeight (radius δ d n) p x : ℂ)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [∀ i, NormedSpace ℝ (F i)] in
private theorem increment_bound (μ : Measure E) [μ.IsAddHaarMeasure] {K B : Set E}
    (hK : IsCompact K) (hB : MeasurableSet B) (hBK : B ⊆ K)
    (p : ∀ i, E → F i) (a : E → ℂ) {δ M A C : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    (hp : ∀ x ∈ K, ∀ i, ‖p i x‖ ≤ M) (ha : ∀ x ∈ K, ‖a x‖ ≤ A) (d n : ℕ)
    (hs : μ.real (smallSet K p (radius δ d n)) ≤ C / 2 ^ n) :
    (∫ x in B, ‖approxTerm δ d (n+1) p a x - approxTerm δ d n p a x‖ ∂μ) ≤
      2 * A * (logBound δ M d * (n + 2 : ℝ)) ^ Fintype.card ι * (C / 2^n) := by
  have hL : 0 ≤ logBound δ M d := by unfold logBound; positivity
  have hS : smallSet K p (radius δ d n) ⊆ K := fun _ hx => hx.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
  refine integral_small_support μ hK.measure_lt_top hB hBK hS _ (by positivity) ?_ ?_
  · intro x hx
    have hterm (k : ℕ) (hk : k ≤ n+1) :
        ‖approxTerm δ d k p a x‖ ≤
          A * (logBound δ M d * (n + 2 : ℝ)) ^ Fintype.card ι := by
      rw [approxTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (ha x hx) ((approxWeight_bound hδ d k p x (hp x hx)).trans ?_)
        (abs_nonneg _) hA.le
      have hk' : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hL) _
    rw [norm_norm, mul_assoc 2, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hterm _ le_rfl) (hterm _ (Nat.le_succ n)))
  · intro x hx hxS
    have he : approxWeight (radius δ d (n+1)) p x = approxWeight (radius δ d n) p x := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : radius δ d n ≤ ‖p i x‖ := le_of_not_gt fun h => hxS ⟨hx, i, h⟩
      rw [regLog_eq (radius_pos hδ _ _) ((radius_anti δ hδ d n).trans hi),
        regLog_eq (radius_pos hδ _ _) hi]
    simp only [approxTerm, he, sub_self, norm_zero]

end Estimates

/-- Arthur's real logarithmic integral lemma, with a continuously varying amplitude. -/
theorem polynomialLogIntegral (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ι : Type*) [Fintype ι] (F : ι → Type*)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (Y : Type*) [TopologicalSpace Y] : PolynomialLogIntegralStatement E μ ι F Y := by
  intro d p hp hpoly hw a ha K B hK hB hBK
  rw [continuous_iff_continuousAt, ← forall_and]
  intro y
  choose w hne using hw y
  obtain ⟨δ, hδ, hlow⟩ := uniform_lower y p hp w hne (((d : ℝ) + 1) * 2 ^ d)
  obtain ⟨M, hupper⟩ := uniform_upper hK y p hp
  obtain ⟨A, hA, hamp⟩ := uniform_near hK y a ha
  obtain ⟨C, hC⟩ := smallSet_measure (F := F) μ hK w d
  refine continuous_integral_series μ hK hBK y
    (fun n z => approxTerm δ d n (p z) (a z))
    (fun z x => a z x * (polynomialLogWeight (p z) x : ℂ)) ?_ ?_
    (summable_bound A C (logBound δ M d) (Fintype.card ι)) ?_
  · intro n
    exact ha.mul (Complex.continuous_ofReal.comp (approxWeight_cont (radius_pos hδ d n) p hp))
  · intro z x
    filter_upwards [approxWeight_eq hδ d (p z) x] with n hn
    simp only [approxTerm, hn]
  · filter_upwards [hlow, hupper, hamp] with z hz hu hb
    intro n
    exact increment_bound μ hK hB hBK (p z) (a z) hδ hA hu hb d n
      (hC (p z) (hpoly z) δ hz n)

end Langlands.Stabilization.Local.WeightedReal
