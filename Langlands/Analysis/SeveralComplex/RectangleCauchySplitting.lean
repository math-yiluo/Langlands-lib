import Langlands.Analysis.DominatedHolomorphicIntegral
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic
import Langlands.Analysis.SeveralComplex.RectangleCauchyIntegral

/-! # Cauchy splitting across a vertical cut

Assign the left edge of an overlap rectangle to the region on its right.
The other three edges give the function on the left. Dependence on the
other complex coordinates is analytic by differentiation under the integral.
-/

open Complex Filter MeasureTheory Metric Set

namespace Langlands.Analysis.SeveralComplex

/-- Integrating over a compact real interval preserves analytic dependence on the
complex parameters when the integrand is jointly continuous. -/
theorem intervalIntegral_analyticOnNhd
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {l r : ℝ} (hlr : l ≤ r) {F : E → ℝ → ℂ}
    (hc : ContinuousOn (fun p : E × ℝ => F p.1 p.2) (U ×ˢ Icc l r))
    (ha : ∀ t ∈ Icc l r, AnalyticOnNhd ℂ (F · t) U) :
    AnalyticOnNhd ℂ (fun p => ∫ t in l..r, F p t) U := by
  classical
  let F₀ (p : E) (t : ℝ) := if p ∈ U then F p t else 0
  let μ := volume.restrict (Ioc l r)
  have hmem : ∀ᵐ t ∂μ, t ∈ Ioc l r := ae_restrict_mem measurableSet_Ioc
  have hmeas (p : E) : AEStronglyMeasurable (F₀ p) μ := by
    by_cases hp : p ∈ U
    · have hfiber : ContinuousOn (F p) (Icc l r) :=
        hc.comp (f := fun t => (p, t))
          (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hp, ht⟩)
      simp only [F₀, hp, ite_true]
      exact (hfiber.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · simpa [F₀, hp] using (aestronglyMeasurable_const (μ := μ) (b := (0 : ℂ)))
  have hdiff : ∀ᵐ t ∂μ, DifferentiableOn ℂ (F₀ · t) U := hmem.mono fun t ht =>
    (ha t (Ioc_subset_Icc_self ht)).differentiableOn.congr fun p hp => by simp [F₀, hp]
  have hbound (p : E) (hp : p ∈ U) : ∃ ε : ℝ, 0 < ε ∧ ball p (2 * ε) ⊆ U ∧
      ∃ B : ℝ → ℝ, Integrable B μ ∧ ∀ᵐ t ∂μ, ∀ q ∈ ball p (2 * ε), ‖F₀ q t‖ ≤ B t := by
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU p hp
    let ε := δ / 4
    have hεU : closedBall p (2 * ε) ⊆ U :=
      (closedBall_subset_ball (by dsimp [ε]; linarith)).trans hδU
    have : ProperSpace E := FiniteDimensional.proper ℂ E
    have hcompact : IsCompact (closedBall p (2 * ε) ×ˢ Icc l r) :=
      (isCompact_closedBall p (2 * ε)).prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn
      (hc.mono (prod_mono hεU (Subset.rfl)))
    refine ⟨ε, by dsimp [ε]; positivity, ball_subset_closedBall.trans hεU,
      fun _ => M, ?_, hmem.mono fun t ht q hq => ?_⟩
    · have : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioc l r
      exact integrable_const M
    · have hq' := ball_subset_closedBall hq
      simpa [F₀, hεU hq'] using hM (q, t) ⟨hq', Ioc_subset_Icc_self ht⟩
  have h := (Langlands.Analysis.dominatedHolomorphicIntegral μ U F₀ hmeas hdiff hbound).2
  apply analyticOnNhd_of_differentiableOn hU (h.congr ?_)
  intro p hp
  rw [intervalIntegral.integral_of_le hlr]
  simp [μ, F₀, hp]

/-- Rectangular Cauchy splitting with sup bounds on the two smaller half-strips.
The bound is proportional to the contour length divided by the margin. -/
theorem exists_rectangle_cauchy_split_with_bound
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {S : Set E} (hS : IsOpen S) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : E × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (S ×ˢ (Icc a b ×ℂ Icc c d))) :
    ∃ g₁ g₂ : E × ℂ → ℂ,
      AnalyticOnNhd ℂ g₁ (S ×ˢ (Iio b ×ℂ Ioo c d)) ∧
      AnalyticOnNhd ℂ g₂ (S ×ˢ (Ioi a ×ℂ Ioo c d)) ∧
      EqOn f (g₁ - g₂) (S ×ˢ (Ioo a b ×ℂ Ioo c d)) ∧
      ∀ ε > 0, ∀ M ≥ 0, (∀ p ∈ S ×ˢ (Icc a b ×ℂ Icc c d), ‖f p‖ ≤ M) →
        (∀ p ∈ S ×ˢ (Iic (b - ε) ×ℂ Icc (c + ε) (d - ε)),
          ‖g₁ p‖ ≤ ‖(2 * Real.pi * I : ℂ)⁻¹‖ * ((2 * (b - a) + (d - c)) * (M / ε))) ∧
        (∀ p ∈ S ×ˢ (Ici (a + ε) ×ℂ Icc (c + ε) (d - ε)),
          ‖g₂ p‖ ≤ ‖(2 * Real.pi * I : ℂ)⁻¹‖ * ((d - c) * (M / ε))) := by
  let leftDomain := S ×ˢ (Iio b ×ℂ Ioo c d)
  let rightDomain := S ×ˢ (Ioi a ×ℂ Ioo c d)
  have ho₁ : IsOpen leftDomain := hS.prod (isOpen_Iio.reProdIm isOpen_Ioo)
  have ho₂ : IsOpen rightDomain := hS.prod (isOpen_Ioi.reProdIm isOpen_Ioo)
  let edge (γ : ℝ → ℂ) (l r : ℝ) (p : E × ℂ) :=
    ∫ t in l..r, (γ t - p.2)⁻¹ * f (p.1, γ t)
  have hedge {U : Set (E × ℂ)} (hU : IsOpen U) (hUS : ∀ p ∈ U, p.1 ∈ S)
      {γ : ℝ → ℂ} (hγ : Continuous γ) {l r : ℝ} (hlr : l ≤ r)
      (hmaps : MapsTo γ (Icc l r) (Icc a b ×ℂ Icc c d))
      (hne : ∀ p ∈ U, ∀ t ∈ Icc l r, γ t ≠ p.2) :
      AnalyticOnNhd ℂ (edge γ l r) U := by
    apply intervalIntegral_analyticOnNhd hU hlr
    · have hd : Continuous (fun q : (E × ℂ) × ℝ => γ q.2 - q.1.2) :=
        (hγ.comp continuous_snd).sub continuous_fst.snd
      have hnum : Continuous (fun q : (E × ℂ) × ℝ => (q.1.1, γ q.2)) :=
        continuous_fst.fst.prodMk (hγ.comp continuous_snd)
      exact (hd.continuousOn.inv₀ (fun q hq => sub_ne_zero.mpr (hne q.1 hq.1 q.2 hq.2))).mul
        (hf.continuousOn.comp hnum.continuousOn fun q hq => ⟨hUS q.1 hq.1, hmaps hq.2⟩)
    · intro t ht p hp
      exact ((analyticAt_const.sub analyticAt_snd).inv (sub_ne_zero.mpr (hne p hp t ht))).mul
        ((hf (p.1, γ t) ⟨hUS p hp, hmaps ht⟩).comp
          (f := fun q : E × ℂ => (q.1, γ t)) (analyticAt_fst.prod analyticAt_const))
  have hhorMaps (y : ℝ) (hy : y ∈ Icc c d) :
      MapsTo (fun t : ℝ => (t : ℂ) + y * I) (Icc a b) (Icc a b ×ℂ Icc c d) :=
    fun _ ht => by simpa [mem_reProdIm, mul_re, mul_im] using And.intro ht hy
  have hvertMaps (x : ℝ) (hx : x ∈ Icc a b) :
      MapsTo (fun t : ℝ => (x : ℂ) + t * I) (Icc c d) (Icc a b ×ℂ Icc c d) :=
    fun _ ht => by simpa [mem_reProdIm, mul_re, mul_im] using And.intro hx ht
  have hhor (y : ℝ) (hy : y ∈ Icc c d) (hne : ∀ p ∈ leftDomain, y ≠ p.2.im) :
      AnalyticOnNhd ℂ (edge (fun t => (t : ℂ) + y * I) a b) leftDomain := by
    refine hedge ho₁ (fun _ hp => hp.1) (by fun_prop) hab (hhorMaps y hy) ?_
    intro p hp t _ he
    exact hne p hp (by simpa [mul_im] using congrArg Complex.im he)
  have hvert {U : Set (E × ℂ)} (hU : IsOpen U) (hUS : ∀ p ∈ U, p.1 ∈ S)
      (x : ℝ) (hx : x ∈ Icc a b) (hne : ∀ p ∈ U, x ≠ p.2.re) :
      AnalyticOnNhd ℂ (edge (fun t => (x : ℂ) + t * I) c d) U := by
    refine hedge hU hUS (by fun_prop) hcd (hvertMaps x hx) ?_
    intro p hp t _ he
    exact hne p hp (by simpa [mul_re] using congrArg Complex.re he)
  let bottom := edge (fun t => (t : ℂ) + c * I) a b
  let top := edge (fun t => (t : ℂ) + d * I) a b
  let right := edge (fun t => (b : ℂ) + t * I) c d
  let left := edge (fun t => (a : ℂ) + t * I) c d
  let D : ℂ := 2 * Real.pi * I
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
    I_ne_zero
  have hbottom : AnalyticOnNhd ℂ bottom leftDomain :=
    hhor c ⟨le_rfl, hcd⟩ fun _ hp => (show c < _ from hp.2.2.1).ne
  have htop : AnalyticOnNhd ℂ top leftDomain :=
    hhor d ⟨hcd, le_rfl⟩ fun _ hp => (show _ < d from hp.2.2.2).ne'
  have hright : AnalyticOnNhd ℂ right leftDomain :=
    hvert ho₁ (fun _ hp => hp.1) b ⟨hab, le_rfl⟩ fun _ hp => (show _ < b from hp.2.1).ne'
  have hleft : AnalyticOnNhd ℂ left rightDomain :=
    hvert ho₂ (fun _ hp => hp.1) a ⟨le_rfl, hab⟩ fun _ hp => (show a < _ from hp.2.1).ne
  refine ⟨fun p => D⁻¹ * (bottom p - top p + I * right p),
    fun p => D⁻¹ * (I * left p), ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact analyticAt_const.mul (((hbottom p hp).sub (htop p hp)).add
      (analyticAt_const.mul (hright p hp)))
  · intro p hp
    exact analyticAt_const.mul (analyticAt_const.mul (hleft p hp))
  · intro p hp
    have h : AnalyticOnNhd ℂ (fun w => f (p.1, w)) (Icc a b ×ℂ Icc c d) :=
      fun w hw => (hf (p.1, w) ⟨hp.1, hw⟩).comp (analyticAt_const.prod analyticAt_id)
    have hf' := rectangleBoundaryIntegral_cauchyFormula h hp.2
    change bottom p - top p + I * right p - I * left p = D * f p at hf'
    change f p = D⁻¹ * (bottom p - top p + I * right p) - D⁻¹ * (I * left p)
    rw [← mul_sub, hf', ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
  · intro ε hε M hM hbound
    have hedge_le {γ : ℝ → ℂ} {l r : ℝ} (hlr : l ≤ r)
        (hγ : MapsTo γ (Icc l r) (Icc a b ×ℂ Icc c d))
        {p : E × ℂ} (hp : p.1 ∈ S) (hsep : ∀ t ∈ Icc l r, ε ≤ ‖γ t - p.2‖) :
        ‖edge γ l r p‖ ≤ (r - l) * (M / ε) := by
      rw [mul_comm, ← abs_of_nonneg (sub_nonneg.mpr hlr)]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      rw [uIoc_of_le hlr]
      intro t ht
      have htc := Ioc_subset_Icc_self ht
      have hnorm := hsep t htc
      calc
        ‖(γ t - p.2)⁻¹ * f (p.1, γ t)‖ = ‖γ t - p.2‖⁻¹ * ‖f (p.1, γ t)‖ := by
          rw [norm_mul, norm_inv]
        _ ≤ ε⁻¹ * M := mul_le_mul (inv_anti₀ hε hnorm) (hbound _ ⟨hp, hγ htc⟩)
          (norm_nonneg _) (inv_nonneg.mpr hε.le)
        _ = M / ε := by rw [div_eq_mul_inv, mul_comm]
    have hhorSep {p : E × ℂ} {y : ℝ} (hy : ε ≤ |y - p.2.im|) (t : ℝ) :
        ε ≤ ‖(t : ℂ) + y * I - p.2‖ :=
      hy.trans (by simpa [sub_im, mul_im] using abs_im_le_norm ((t : ℂ) + y * I - p.2))
    have hvertSep {p : E × ℂ} {x : ℝ} (hx : ε ≤ |x - p.2.re|) (t : ℝ) :
        ε ≤ ‖(x : ℂ) + t * I - p.2‖ :=
      hx.trans (by simpa [sub_re, mul_re] using abs_re_le_norm ((x : ℂ) + t * I - p.2))
    constructor
    · intro p hp
      obtain ⟨hpS, hpRe, hpIm₁, hpIm₂⟩ := hp
      have hbc : ε ≤ |c - p.2.im| := by
        rw [abs_sub_comm]
        exact (show ε ≤ p.2.im - c by linarith).trans (le_abs_self _)
      have htd : ε ≤ |d - p.2.im| := (show ε ≤ d - p.2.im by linarith).trans (le_abs_self _)
      have hrb : ε ≤ |b - p.2.re| :=
        (show ε ≤ b - p.2.re by linarith [show p.2.re ≤ b - ε from hpRe]).trans
          (le_abs_self _)
      have hbottom' := hedge_le hab (hhorMaps c ⟨le_rfl, hcd⟩) hpS (fun t _ => hhorSep hbc t)
      have htop' := hedge_le hab (hhorMaps d ⟨hcd, le_rfl⟩) hpS (fun t _ => hhorSep htd t)
      have hright' := hedge_le hcd (hvertMaps b ⟨hab, le_rfl⟩) hpS (fun t _ => hvertSep hrb t)
      change ‖D⁻¹ * (bottom p - top p + I * right p)‖ ≤ ‖D⁻¹‖ * _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        ‖bottom p - top p + I * right p‖ ≤ ‖bottom p - top p‖ + ‖I * right p‖ :=
          norm_add_le _ _
        _ ≤ ‖bottom p‖ + ‖top p‖ + ‖right p‖ := by
          rw [norm_mul, norm_I, one_mul]
          exact add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ (b - a) * (M / ε) + (b - a) * (M / ε) + (d - c) * (M / ε) :=
          add_le_add (add_le_add hbottom' htop') hright'
        _ = (2 * (b - a) + (d - c)) * (M / ε) := by ring
    · intro p hp
      have hla : ε ≤ |a - p.2.re| := by
        rw [abs_sub_comm]
        exact (show ε ≤ p.2.re - a by
          linarith [show a + ε ≤ p.2.re from hp.2.1]).trans (le_abs_self _)
      have hleft' := hedge_le hcd (hvertMaps a ⟨le_rfl, hab⟩) hp.1 (fun t _ => hvertSep hla t)
      change ‖D⁻¹ * (I * left p)‖ ≤ ‖D⁻¹‖ * _
      rw [norm_mul, norm_mul, norm_I, one_mul]
      exact mul_le_mul_of_nonneg_left hleft' (norm_nonneg _)

/-- Splitting a holomorphic function on a rectangular overlap into functions on the
left and right. The coordinates in `E` are complex parameters. -/
theorem exists_rectangle_cauchy_split
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {S : Set E} (hS : IsOpen S) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : E × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (S ×ˢ (Icc a b ×ℂ Icc c d))) :
    ∃ g₁ g₂ : E × ℂ → ℂ,
      AnalyticOnNhd ℂ g₁ (S ×ˢ (Iio b ×ℂ Ioo c d)) ∧
      AnalyticOnNhd ℂ g₂ (S ×ˢ (Ioi a ×ℂ Ioo c d)) ∧
      EqOn f (g₁ - g₂) (S ×ˢ (Ioo a b ×ℂ Ioo c d)) := by
  obtain ⟨g₁, g₂, h₁, h₂, heq, _⟩ := exists_rectangle_cauchy_split_with_bound hS hab hcd hf
  exact ⟨g₁, g₂, h₁, h₂, heq⟩

/-- An open neighborhood of a product of two compact sets contains a product neighborhood. -/
theorem exists_open_product_neighborhood
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : Set X} {L : Set Y}
    (hK : IsCompact K) (hL : IsCompact L) {O : Set (X × Y)}
    (hO : IsOpen O) (h : K ×ˢ L ⊆ O) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ L ⊆ V ∧ U ×ˢ V ⊆ O := by
  have hN := hO.mem_nhdsSet.mpr h
  rw [hK.nhdsSet_prod_eq hL] at hN
  obtain ⟨U', hU', V', hV', hprod⟩ := Filter.mem_prod_iff.mp hN
  obtain ⟨U, hUo, hKU, hU⟩ := mem_nhdsSet_iff_exists.mp hU'
  obtain ⟨V, hVo, hLV, hV⟩ := mem_nhdsSet_iff_exists.mp hV'
  exact ⟨U, V, hUo, hVo, hKU, hLV, (prod_mono hU hV).trans hprod⟩

/-- An open neighborhood of a vertical segment contains a closed rectangle around it. -/
theorem exists_rectangle_neighborhood {V : Set ℂ} (hV : IsOpen V) {s c d : ℝ}
    (hcd : c ≤ d) (hface : ({s} ×ℂ Icc c d) ⊆ V) :
    ∃ a b c' d' : ℝ, a < s ∧ s < b ∧ c' < c ∧ d < d' ∧
      (Icc a b ×ℂ Icc c' d') ⊆ V := by
  let e := equivRealProdCLM.symm
  have hsub : ({s} : Set ℝ) ×ˢ Icc c d ⊆ e ⁻¹' V := by
    intro p hp
    exact hface (show e p ∈ ({s} ×ℂ Icc c d) from by
      simpa only [mem_reProdIm, e, equivRealProdCLM_symm_apply_re,
        equivRealProdCLM_symm_apply_im] using And.intro hp.1 hp.2)
  obtain ⟨A, B, hoA, hoB, hsA, hIB, hAB⟩ :=
    exists_open_product_neighborhood isCompact_singleton isCompact_Icc
      (hV.preimage e.continuous) hsub
  obtain ⟨a, b, _, hsab, hab⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hoA.mem_nhds (hsA (mem_singleton s)))
  obtain ⟨c', c'', _, hccI, hcI⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hoB.mem_nhds (hIB ⟨le_rfl, hcd⟩))
  obtain ⟨d'', d', _, hddI, hdI⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hoB.mem_nhds (hIB ⟨hcd, le_rfl⟩))
  obtain ⟨hass, hsbb⟩ := Icc_mem_nhds_iff.mp hsab
  obtain ⟨hc'c, hcc''⟩ := Icc_mem_nhds_iff.mp hccI
  obtain ⟨hd''d, hdd'⟩ := Icc_mem_nhds_iff.mp hddI
  have hI : Icc c' d' ⊆ B := by
    intro t ht
    rcases lt_or_ge t c with htc | hct
    · exact hcI ⟨ht.1, htc.le.trans hcc''.le⟩
    rcases le_or_gt t d with htd | hdt
    · exact hIB ⟨hct, htd⟩
    · exact hdI ⟨hd''d.le.trans hdt.le, ht.2⟩
  refine ⟨a, b, c', d', hass, hsbb, hc'c, hdd', fun z hz => ?_⟩
  have hp := hAB (show (z.re, z.im) ∈ A ×ˢ B from ⟨hab hz.1, hI hz.2⟩)
  change e (z.re, z.im) ∈ V at hp
  simpa only [e, ← equivRealProdCLM_apply, ContinuousLinearEquiv.symm_apply_apply] using hp

/-- Additive splitting near two closed half-strips with a compact parameter set. The overlap
of the two resulting open neighborhoods lies in the prescribed open set. -/
theorem exists_cauchy_split_near_rectangle_face
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {K : Set E} (hK : IsCompact K) {s c d : ℝ} (hcd : c ≤ d)
    {O : Set (E × ℂ)} (hO : IsOpen O) (hface : K ×ˢ ({s} ×ℂ Icc c d) ⊆ O)
    {f : E × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f O) :
    ∃ L R : Set (E × ℂ), IsOpen L ∧ IsOpen R ∧
      K ×ˢ (Iic s ×ℂ Icc c d) ⊆ L ∧ K ×ˢ (Ici s ×ℂ Icc c d) ⊆ R ∧
      L ∩ R ⊆ O ∧ ∃ g₁ g₂ : E × ℂ → ℂ,
      AnalyticOnNhd ℂ g₁ L ∧ AnalyticOnNhd ℂ g₂ R ∧ EqOn f (g₁ - g₂) (L ∩ R) := by
  obtain ⟨S, V, hS, hV, hKS, hFV, hSV⟩ :=
    exists_open_product_neighborhood hK (isCompact_singleton.reProdIm isCompact_Icc) hO hface
  obtain ⟨a', b', c', d', has, hsb, hcc, hdd, hrectangle⟩ :=
    exists_rectangle_neighborhood hV hcd hFV
  let L := S ×ˢ (Iio b' ×ℂ Ioo c' d')
  let R := S ×ˢ (Ioi a' ×ℂ Ioo c' d')
  have hcl : c' ≤ d' := hcc.le.trans (hcd.trans hdd.le)
  have hsub : S ×ˢ (Icc a' b' ×ℂ Icc c' d') ⊆ O :=
    (prod_mono (Subset.rfl) hrectangle).trans hSV
  obtain ⟨g₁, g₂, hg₁, hg₂, heq⟩ :=
    exists_rectangle_cauchy_split hS (has.le.trans hsb.le) hcl (hf.mono hsub)
  have hinter : L ∩ R ⊆ S ×ˢ (Ioo a' b' ×ℂ Ioo c' d') := fun _ hp =>
    ⟨hp.1.1, ⟨hp.2.2.1, hp.1.2.1⟩, hp.1.2.2⟩
  refine ⟨L, R, hS.prod (isOpen_Iio.reProdIm isOpen_Ioo),
    hS.prod (isOpen_Ioi.reProdIm isOpen_Ioo), ?_, ?_, ?_,
    g₁, g₂, hg₁, hg₂, heq.mono hinter⟩
  · intro p hp
    exact ⟨hKS hp.1, (show _ ≤ s from hp.2.1).trans_lt hsb,
      hcc.trans_le hp.2.2.1, hp.2.2.2.trans_lt hdd⟩
  · intro p hp
    exact ⟨hKS hp.1, has.trans_le (show s ≤ _ from hp.2.1),
      hcc.trans_le hp.2.2.1, hp.2.2.2.trans_lt hdd⟩
  · have hrect : (Ioo a' b' ×ℂ Ioo c' d') ⊆ (Icc a' b' ×ℂ Icc c' d') := fun _ hz =>
      ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    exact hinter.trans ((prod_mono (Subset.rfl) hrect).trans hsub)

/-- Additive splitting along a coordinate cut. A linear change of the selected complex
coordinate permits either a real or an imaginary cut. -/
theorem exists_cauchy_split_near_coordinate_face
    {ι : Type} [Fintype ι] [DecidableEq ι] {K : Set (ι → ℂ)} (hK : IsCompact K)
    (i : ι) (e : ℂ ≃L[ℂ] ℂ) {s c d : ℝ} (hcd : c ≤ d)
    (hIm : ∀ x ∈ K, (e (x i)).im ∈ Icc c d)
    {O : Set (ι → ℂ)} (hO : IsOpen O)
    (hface : ∀ x ∈ K, ∀ z ∈ ({s} ×ℂ Icc c d), Function.update x i (e.symm z) ∈ O)
    {f : (ι → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f O) :
    ∃ L R : Set (ι → ℂ), IsOpen L ∧ IsOpen R ∧
      {x ∈ K | (e (x i)).re ≤ s} ⊆ L ∧ {x ∈ K | s ≤ (e (x i)).re} ⊆ R ∧
      L ∩ R ⊆ O ∧ ∃ g₁ g₂ : (ι → ℂ) → ℂ,
      AnalyticOnNhd ℂ g₁ L ∧ AnalyticOnNhd ℂ g₂ R ∧ EqOn f (g₁ - g₂) (L ∩ R) := by
  let insert : ((ι → ℂ) × ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun p => Function.update p.1 i (e.symm p.2)
      map_add' := fun p q => by
        ext j
        by_cases hj : j = i <;> simp [Function.update, hj]
      map_smul' := fun r p => by
        ext j
        by_cases hj : j = i
        · simpa [Function.update, hj, smul_eq_mul] using map_smul e.symm r p.2
        · simp [Function.update, hj] }
  let u := insert.toContinuousLinearMap
  let v : (ι → ℂ) →L[ℂ] (ι → ℂ) × ℂ :=
    (ContinuousLinearMap.id ℂ (ι → ℂ)).prod
      (e.toContinuousLinearMap.comp (ContinuousLinearMap.proj i))
  have huv (x : ι → ℂ) : u (v x) = x := by
    change Function.update x i (e.symm (e (x i))) = x
    rw [e.symm_apply_apply, Function.update_eq_self]
  obtain ⟨L, R, hL, hR, hKL, hKR, hLR, g₁, g₂, hg₁, hg₂, heq⟩ :=
    exists_cauchy_split_near_rectangle_face hK hcd (hO.preimage u.continuous)
      (fun p hp => hface p.1 hp.1 p.2 hp.2)
      (hf.comp (u.analyticOnNhd _) fun _ hp => hp)
  refine ⟨v ⁻¹' L, v ⁻¹' R, hL.preimage v.continuous, hR.preimage v.continuous,
    ?_, ?_, ?_, g₁ ∘ v, g₂ ∘ v, hg₁.comp (v.analyticOnNhd _) (fun _ hx => hx),
    hg₂.comp (v.analyticOnNhd _) (fun _ hx => hx), ?_⟩
  · intro x hx
    exact hKL ⟨hx.1, hx.2, hIm x hx.1⟩
  · intro x hx
    exact hKR ⟨hx.1, hx.2, hIm x hx.1⟩
  · intro x hx
    simpa only [mem_preimage, huv] using hLR (show v x ∈ L ∩ R from hx)
  · intro x hx
    have h := heq (show v x ∈ L ∩ R from hx)
    change f (u (v x)) = g₁ (v x) - g₂ (v x) at h
    simpa only [huv, Pi.sub_apply, Function.comp_apply] using h

end Langlands.Analysis.SeveralComplex
