import Langlands.Global.GeneralLinearResidualDatumOrbitPlane

/-! # Regrouping the paired probes returning to the exponent -/
noncomputable section
open Filter MeasureTheory Langlands.Analysis
open scoped Classical Topology ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart
variable {ι α : Type*} [Fintype ι] {b : ℕ} {s : Fin b → ℂ} {L : Fin b → α}
    {D : HeightIntervalChart b} {x : ℝ → D.Centre} {K B : ℝ} {q N m : ℕ}
local notation "Z" => (Fin b → ℂ)
local notation "Y" => (Fin b → ℝ)
local notation "W" => Equiv.Perm (Fin b)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

/-- The exact complex integral of a fixed kernel against a moving paired test. -/
def probeIntegral (D : HeightIntervalChart b) (x : ℝ → D.Centre) (s : Z) (K : ℝ) (p : ℕ)
    (τ : W) (f : Z → ℂ) (a : ℝ × ℕ) : ℂ :=
  ∫ v, let z := D.planeParameter (x a.1) v
       f z * pairedProbe s K p a τ z

private theorem integrable_probe {T : ℝ} {f : Z → ℂ} (p n : ℕ) (τ : W)
    (hB : ∀ z : Fin b → ℂ, (∀ i, (z i).re = (1 + T⁻¹) * (s i).re) →
      scaledHeightTilt s z T K ≤ B ∧ ∀ e : Equiv.Perm (Fin b), scaledHeightTilt s (reflectedHeight z ∘ e) T K ≤ B)
    (hx : ∀ v i, (D.planeParameter (x T) v i).re = (1 + T⁻¹) * (s i).re)
    (hi : Integrable (fun v => f (D.planeParameter (x T) v))) :
    Integrable (fun v => f (D.planeParameter (x T) v) *
      pairedProbe s K p (T,n) τ (D.planeParameter (x T) v)) := by
  have hc := (continuous_pairedProbe s K p (T,n) τ).comp (D.continuous_planeParameter (x T))
  refine hi.mul_bdd (c := Real.exp B ^ p * Real.exp B ^ p) hc.aestronglyMeasurable ?_
  filter_upwards with v
  have h := hB _ (hx v)
  simp only [pairedProbe, norm_mul, Complex.norm_conj, norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
    ((heightConcentration_le _ _ _ _ _).trans (Real.exp_le_exp.mpr h.1)) p)
    (pow_le_pow_left₀ (norm_nonneg _)
      ((heightConcentration_le _ _ _ _ _).trans (Real.exp_le_exp.mpr (h.2 τ))) p)
    (by positivity) (by positivity)

omit [Fintype ι] in
private theorem growth_sum (I : Finset ι) (f : ι → Z → ℂ)
    (hg : ∀ i, D.HasScaledPlaneGrowth x (fun T v => f i (D.planeParameter (x T) v)) q N) :
    D.HasScaledPlaneGrowth x (fun T v => ∑ i ∈ I, f i (D.planeParameter (x T) v)) q N := by
  unfold HasScaledPlaneGrowth at hg
  choose A ha hA using hg
  refine ⟨∑ i ∈ I, A i, Finset.sum_nonneg (fun i _ => ha i), fun T ht v => ?_⟩
  rw [Finset.sum_mul, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hA i T ht v)

variable (y : D.Centre) (hy : ∀ i, (s i).im = y.val (D.slots i).1)
    (hB : ∀ T : ℝ, 0 < T → ∀ z : Fin b → ℂ, (∀ i, (z i).re = (1 + T⁻¹) * (s i).re) →
      scaledHeightTilt s z T K ≤ B ∧ ∀ e : Equiv.Perm (Fin b), scaledHeightTilt s (reflectedHeight z ∘ e) T K ≤ B)
    (hx : ∀ T : ℝ, 1 ≤ T → ∀ v i, (D.planeParameter (x T) v i).re = (1 + T⁻¹) * (s i).re)
    (ho : ∀ T : ℝ, 1 ≤ T → D.HasOrbitIsometries (x T) L s)
    (hq : q - m < D.k - 1)

include hy hB hx ho hq in
theorem tendsto_sum_probeIntegral (τ : ι → W) (f : ι → Z → ℂ)
    (hi : ∀ i, ∀ T : ℝ, 1 ≤ T → Integrable (fun v => f i (D.planeParameter (x T) v)))
    (hg : ∀ i, D.HasScaledPlaneGrowth x (fun T v => f i (D.planeParameter (x T) v)) q N)
    (hl : D.HasLocalPlaneBound x (fun T v => datumOrbitSum L s
      (fun z => ∑ i ∈ Finset.univ.filter (fun i => reflectedHeight s ∘ τ i = s), f i z)
      (D.planeParameter (x T) v)) s q m) :
    Tendsto (fun a => ∑ i, D.probeIntegral x s K (D.k + N + m) (τ i) (f i) a)
      (atTop.curry atTop) (𝓝 0) := by
  let p := D.k + N + m
  let I := Finset.univ.filter (fun i => reflectedHeight s ∘ τ i = s)
  let F := fun z : Z => ∑ i ∈ I, f i z
  let P := fun i => D.probeIntegral x s K p (τ i) (f i)
  have hmatch (i) : i ∈ I ↔ reflectedHeight s ∘ τ i = s := by simp [I]
  have h₁ : Tendsto (fun a => ∑ i ∈ Finset.univ \ I, P i a) (atTop.curry atTop) (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ \ I) fun i hi' =>
      D.tendsto_pairedProbe s y hy x (τ i) _ hB hx (hi i) (hg i)
        (fun he => ((Finset.mem_sdiff.mp hi').2 ((hmatch i).mpr he)).elim) hq
    rw [Finset.sum_const_zero] at h
    exact h
  suffices h₂ : Tendsto (fun a => ∑ i ∈ I, P i a) (atTop.curry atTop) (𝓝 0) by
    have h := h₁.add h₂
    simp only [Finset.sum_sdiff (Finset.subset_univ I), add_zero] at h
    exact h
  rcases I.eq_empty_or_nonempty with hI | ⟨j,hj⟩
  · simp only [hI, Finset.sum_empty]; exact tendsto_const_nhds
  have hj' := (hmatch j).mp hj
  have hF (T : ℝ) (ht : 1 ≤ T) : Integrable (fun v => F (D.planeParameter (x T) v)) :=
    integrable_finsetSum _ fun i _ => hi i T ht
  have hG := HasScaledPlaneGrowth.orbit (f := F) (growth_sum I f hg) ho
  have hlim := D.tendsto_pairedProbe s y hy x (τ j) _ hB hx
    (fun T ht => (ho T ht).integrable_sum (f := F) (hF T ht)) hG (fun _ => hl) hq
  let c : ℂ := Fintype.card (datumStabilizer L s)
  have hc : c ≠ 0 := by unfold c; exact_mod_cast Fintype.card_ne_zero
  have ht := hlim.const_mul c⁻¹
  rw [mul_zero] at ht
  apply ht.congr'
  rw [EventuallyEq, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  filter_upwards with n
  have hi' := integrable_probe p n (τ j) (hB T (one_pos.trans_le hT)) (hx T hT) (hF T hT)
  change c⁻¹ * D.probeIntegral x s K p (τ j) (datumOrbitSum L s F) (T,n) = ∑ i ∈ I, P i (T,n)
  rw [probeIntegral]
  dsimp only
  rw [(ho T hT).integral_probe K p (T,n) hj' F hi', inv_mul_cancel_left₀ hc]
  simp only [F, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_probe p n (τ j) (hB T (one_pos.trans_le hT))
    (hx T hT) (hi i T hT))]
  refine Finset.sum_congr rfl fun i hi' => ?_
  unfold P probeIntegral
  apply integral_congr_ae
  filter_upwards with v
  simp only [pairedProbe, heightConcentration_reflected _ _ _ _ ((hmatch i).mp hi') hj']

private theorem weyl_bound (u : Y) (τ : W) {T : ℝ} (ht : 1 ≤ T)
    (z : Z) (hz : ∀ i, (z i).re = (1 + T⁻¹) * (s i).re) :
    ‖weylHeightTest τ 0 u z‖ ≤ Real.exp (∑ i, 2 * ‖s‖ * |u i|) := by
  rw [← Complex.norm_conj, weylHeightTest_conj, show heightShiftCharacter 0 z = 1 by simp [heightShiftCharacter],
    map_one, one_mul]
  simp only [heightShiftCharacter, Complex.norm_exp, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.conj_re, neg_mul, Finset.sum_neg_distrib,
    neg_neg, Real.exp_le_exp]
  refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
  have ht' : 0 < T := by linarith
  rw [abs_mul, hz, abs_mul, abs_of_pos (by positivity : 0 < 1 + T⁻¹)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [inv_le_one_of_one_le₀ ht])
    ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm s _)) (abs_nonneg _) (by norm_num)) (abs_nonneg _)

include hy hB hx ho hq in
theorem mem_concentrationGram_of_orbit (τ : ι → W) (f : ι → Z → ℂ)
    (hi : ∀ i, ∀ T : ℝ, 1 ≤ T → Integrable (fun v => f i (D.planeParameter (x T) v)))
    (hg : ∀ i, D.HasScaledPlaneGrowth x (fun T v => f i (D.planeParameter (x T) v)) q N)
    (hl : ∀ u, D.HasLocalPlaneBound x (fun T v => datumOrbitSum L s
      (fun z => ∑ i ∈ Finset.univ.filter (fun i => reflectedHeight s ∘ τ i = s),
        f i z * weylHeightTest (τ i) 0 u z) (D.planeParameter (x T) v)) s q m)
    {A : Y → Y → ℂ} (he : ∀ T : ℝ, 1 ≤ T → A = ∑ i,
      D.planeEntry (x T) (τ i) (fun v => f i (D.planeParameter (x T) v))) :
    A ∈ concentrationGram s K (D.k + N + m) := by
  rw [mem_concentrationGram]
  intro u
  let F := fun i (z : Z) => f i z * weylHeightTest (τ i) 0 u z
  let M := Real.exp (∑ i, 2 * ‖s‖ * |u i|)
  have hi' (i) (T : ℝ) (ht : 1 ≤ T) : Integrable (fun v => F i (D.planeParameter (x T) v)) := by
    have hc := (weylHeightTest_differentiable (τ i) 0 u).continuous.comp (D.continuous_planeParameter (x T))
    exact (hi i T ht).mul_bdd (c := M) hc.aestronglyMeasurable (Eventually.of_forall fun v =>
      weyl_bound u (τ i) ht _ (hx T ht v))
  have hg' (i) : D.HasScaledPlaneGrowth x (fun T v => F i (D.planeParameter (x T) v)) q N := by
    obtain ⟨B,hb,h⟩ := hg i
    have hm : 0 ≤ M := (Real.exp_pos _).le
    refine ⟨B*M,by positivity,fun T ht v => ?_⟩
    unfold F
    rw [norm_mul]
    refine (mul_le_mul (h T ht v) (weyl_bound u (τ i) ht _ (hx T ht v)) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold M
    ring
  have h := tendsto_sum_probeIntegral y hy hB hx ho hq τ F hi' hg' (hl u)
  have h' : Tendsto (fun a => conj (∑ i, D.probeIntegral x s K (D.k + N + m) (τ i) (F i) a))
      (atTop.curry atTop) (𝓝 0) := by
    simpa only [map_zero, Function.comp_def] using (Complex.continuous_conj.tendsto 0).comp h
  apply h'.congr'
  rw [EventuallyEq, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  filter_upwards with n
  rw [he T hT, map_sum]
  have he' (i) : conj (D.probeIntegral x s K (D.k + N + m) (τ i) (F i) (T,n)) =
      gramTest (concentrationCoeffs s K (D.k + N + m) (T,n)) u
        (D.planeEntry (x T) (τ i) (fun v => f i (D.planeParameter (x T) v))) := by
    apply (starRingEnd ℂ).injective
    rw [starRingEnd_self_apply, D.conj_gramTest_planeEntry _ _ _ _ _ _ (hi i T hT)]
    rfl
  simp only [he', gramTest, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Langlands.Global.GeneralLinearResidual.HeightIntervalChart
