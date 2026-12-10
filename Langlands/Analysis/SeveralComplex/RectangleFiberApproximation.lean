import Langlands.Analysis.SeveralComplex.RectangleCauchySplitting

/-! # Holomorphic approximation in the coordinate of a rectangular cut -/

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Topology

namespace Langlands.Analysis.SeveralComplex

private theorem exists_center_of_separated_line
    {L : Set ℂ} (hL : IsCompact L) {γ : ℝ → ℂ} {l r s : ℝ} {u : ℂ}
    (hline : ∀ t ∈ Icc l r, ((γ t) * (starRingEnd ℂ) u).re = s)
    (hLside : ∀ z ∈ L, s < (z * (starRingEnd ℂ) u).re) :
    ∃ center : ℂ, ∀ z ∈ L, ∀ t ∈ Icc l r, ‖z - center‖ < ‖γ t - center‖ := by
  have hproj : Continuous (fun z : ℂ => (z * (starRingEnd ℂ) u).re) :=
    continuous_re.comp (continuous_id.mul continuous_const)
  obtain ⟨s', hss', hproj'⟩ := hL.exists_forall_le' hproj.continuousOn hLside
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn continuous_normSq.continuousOn
  let R : ℝ := (|M| + 1) / (2 * (s' - s))
  have hgap : 0 < s' - s := sub_pos.mpr hss'
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hRgap : R * (2 * (s' - s)) = |M| + 1 :=
    div_mul_cancel₀ _ (by positivity)
  let center : ℂ := (R : ℂ) * u
  have hexpand (z : ℂ) :
      normSq (z - center) =
        normSq z + normSq center - 2 * R * (z * (starRingEnd ℂ) u).re := by
    rw [normSq_sub]
    have h : z * (starRingEnd ℂ) center = (R : ℂ) * (z * (starRingEnd ℂ) u) := by
      simp only [center, map_mul, conj_ofReal]
      ring
    rw [h, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_assoc]
  refine ⟨center, fun z hz t ht => ?_⟩
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    hexpand, hexpand, hline t ht]
  have hzM : normSq z ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz)
  have hz' := mul_le_mul_of_nonneg_left (hproj' z hz) (show 0 ≤ 2 * R by positivity)
  linarith only [hzM, hz', hRgap, le_abs_self M, normSq_nonneg (γ t)]

private theorem exists_edge_approximation
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {S K : Set E} (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    {L W : Set ℂ} (hL : IsCompact L) (hLn : L.Nonempty)
    {f : E × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (S ×ˢ W))
    {γ : ℝ → ℂ} (hγ : Continuous γ) {l r : ℝ} (hlr : l ≤ r)
    (hγW : MapsTo γ (Icc l r) W) {center : ℂ}
    (hsep : ∀ z ∈ L, ∀ t ∈ Icc l r, ‖z - center‖ < ‖γ t - center‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E × ℂ → ℂ, AnalyticOnNhd ℂ g (S ×ˢ (univ : Set ℂ)) ∧
      ∀ p ∈ K ×ˢ L, ‖(∫ t in l..r, (γ t - p.2)⁻¹ * f (p.1, γ t)) - g p‖ < ε := by
  have hcenter (t : ℝ) (ht : t ∈ Icc l r) : γ t - center ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (hsep _ hLn.choose_spec t ht))
  have hkernel (z : ℂ) (hz : z ∈ L) (t : ℝ) (ht : t ∈ Icc l r) : γ t - z ≠ 0 := by
    intro heq
    exact (hsep z hz t ht).ne (by rw [sub_eq_zero.mp heq])
  let q (z : ℂ) (t : ℝ) := (z - center) / (γ t - center)
  have hqcont : ContinuousOn (fun v : ℂ × ℝ => q v.1 v.2) (univ ×ˢ Icc l r) :=
    (continuous_fst.sub continuous_const).continuousOn.div
      ((hγ.comp continuous_snd).sub continuous_const).continuousOn
      (fun v hv => hcenter v.2 hv.2)
  have hq (z : ℂ) (hz : z ∈ L) (t : ℝ) (ht : t ∈ Icc l r) : ‖q z t‖ < 1 := by
    change ‖(z - center) / (γ t - center)‖ < 1
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hcenter t ht))]
    exact hsep z hz t ht
  obtain ⟨v, hv, hmax⟩ := (hL.prod isCompact_Icc).exists_isMaxOn
    (hLn.prod (nonempty_Icc.mpr hlr)) ((hqcont.mono (prod_mono (subset_univ _) Subset.rfl)).norm)
  let ρ := ‖q v.1 v.2‖
  let X := S ×ˢ (univ : Set ℂ)
  let H (p : E × ℂ) (t : ℝ) := f (p.1, γ t)
  let B (p : E × ℂ) (t : ℝ) := (γ t - p.2)⁻¹ * H p t
  let P (n : ℕ) (p : E × ℂ) (t : ℝ) :=
    (γ t - center)⁻¹ * (∑ j ∈ Finset.range n, q p.2 t ^ j) * H p t
  have hH : ContinuousOn (fun w : (E × ℂ) × ℝ => H w.1 w.2) (X ×ˢ Icc l r) :=
    hf.continuousOn.comp (continuous_fst.fst.prodMk (hγ.comp continuous_snd)).continuousOn
      (fun _ hw => ⟨hw.1.1, hγW hw.2⟩)
  have hB : ContinuousOn (fun w : (E × ℂ) × ℝ => B w.1 w.2) ((K ×ˢ L) ×ˢ Icc l r) :=
    (((hγ.comp continuous_snd).sub continuous_fst.snd).continuousOn.inv₀
      (fun w hw => hkernel w.1.2 hw.1.2 w.2 hw.2)).mul
      (hH.mono (prod_mono (prod_mono hKS (subset_univ _)) Subset.rfl))
  have hP (n : ℕ) : ContinuousOn (fun w : (E × ℂ) × ℝ => P n w.1 w.2) (X ×ˢ Icc l r) := by
    have hq' := hqcont.comp (continuous_fst.snd.prodMk continuous_snd).continuousOn
      (fun (w : (E × ℂ) × ℝ) (hw : w ∈ X ×ˢ Icc l r) => ⟨mem_univ _, hw.2⟩)
    exact ((((hγ.comp continuous_snd).sub continuous_const).continuousOn.inv₀
      (fun w hw => hcenter w.2 hw.2)).mul
      (continuousOn_finsetSum _ (fun j _ => hq'.pow j))).mul hH
  obtain ⟨M, hM⟩ := ((hK.prod hL).prod isCompact_Icc).exists_bound_of_continuousOn hB
  have hsmall : Tendsto (fun n : ℕ => M * ρ ^ n * |r - l|) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => ρ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (hq _ hv.1 _ hv.2)
    simpa using (Tendsto.const_mul M hpow).mul_const |r - l|
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hsmall) ε hε
  refine ⟨fun p => ∫ t in l..r, P n p t, ?_, ?_⟩
  · apply intervalIntegral_analyticOnNhd (hS.prod isOpen_univ) hlr (hP n)
    intro t ht p hp
    have hq' : AnalyticAt ℂ (fun w : E × ℂ => q w.2 t) p :=
      (analyticAt_snd.sub analyticAt_const).div analyticAt_const (hcenter t ht)
    exact (analyticAt_const.mul
      (Finset.analyticAt_fun_sum _ (fun j _ => hq'.pow j))).mul
      ((hf (p.1, γ t) ⟨hp.1, hγW ht⟩).comp
        (f := fun w : E × ℂ => (w.1, γ t)) (analyticAt_fst.prod analyticAt_const))
  · intro p hp
    have hpX : p ∈ X := ⟨hKS hp.1, mem_univ _⟩
    have hb : IntervalIntegrable (B p) volume l r :=
      (hB.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => ⟨hp, ht⟩)).intervalIntegrable_of_Icc hlr
    have ha : IntervalIntegrable (P n p) volume l r :=
      ((hP n).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => ⟨hpX, ht⟩)).intervalIntegrable_of_Icc hlr
    change ‖(∫ t in l..r, B p t) - (∫ t in l..r, P n p t)‖ < ε
    rw [← intervalIntegral.integral_sub hb ha]
    have hMρ : 0 ≤ M := (norm_nonneg (B p l)).trans (hM (p, l) ⟨hp, ⟨le_rfl, hlr⟩⟩)
    have hn' : M * ρ ^ n * |r - l| < ε :=
      (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hn n le_rfl)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := M * ρ ^ n) ?_).trans_lt hn'
    intro t ht
    have ht' : t ∈ Icc l r := by
      rw [uIoc_of_le hlr] at ht
      exact Ioc_subset_Icc_self ht
    have hgeom := geom_sum_mul_neg (q p.2 t) n
    have hden : 1 - q p.2 t = (γ t - p.2) / (γ t - center) := by
      dsimp [q]
      field_simp [hcenter t ht']
      ring
    rw [hden, ← mul_div_assoc, div_eq_iff (hcenter t ht')] at hgeom
    have hs : (γ t - center)⁻¹ * (∑ j ∈ Finset.range n, q p.2 t ^ j) =
        (γ t - p.2)⁻¹ * (1 - q p.2 t ^ n) := by
      field_simp [hcenter t ht', hkernel p.2 hp.2 t ht']
      linear_combination hgeom
    have hrem : B p t - P n p t = B p t * q p.2 t ^ n := by
      dsimp [B, P]
      rw [hs]
      ring
    rw [hrem, norm_mul, norm_pow]
    exact mul_le_mul (hM (p, t) ⟨hp, ht'⟩)
      (pow_le_pow_left₀ (norm_nonneg _) (hmax (show (p.2, t) ∈ L ×ˢ Icc l r from ⟨hp.2, ht'⟩)) n)
      (by positivity) hMρ

/-- Approximate on a compact subset of a parameter set times an open rectangle
by functions extending in the rectangular coordinate to the whole plane. -/
theorem exists_analytic_approximation_on_rectangle
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {S K : Set E} (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {L : Set ℂ} (hL : IsCompact L) (hLsub : L ⊆ Ioo a b ×ℂ Ioo c d)
    {f : E × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (S ×ˢ (Icc a b ×ℂ Icc c d)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E × ℂ → ℂ, AnalyticOnNhd ℂ g (S ×ˢ (univ : Set ℂ)) ∧
      ∀ p ∈ K ×ˢ L, ‖f p - g p‖ < ε := by
  rcases L.eq_empty_or_nonempty with rfl | hLn
  · exact ⟨0, analyticOnNhd_const, by simp⟩
  let edge (γ : ℝ → ℂ) (l r : ℝ) (p : E × ℂ) :=
    ∫ t in l..r, (γ t - p.2)⁻¹ * f (p.1, γ t)
  let D : ℂ := 2 * Real.pi * I
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
    I_ne_zero
  let η := ε / (4 * (‖D⁻¹‖ + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have happ {γ : ℝ → ℂ} (hγ : Continuous γ) {l r : ℝ} (hlr : l ≤ r)
      (hγW : MapsTo γ (Icc l r) (Icc a b ×ℂ Icc c d)) (u : ℂ) (s : ℝ)
      (hline : ∀ t ∈ Icc l r, (γ t * (starRingEnd ℂ) u).re = s)
      (hside : ∀ z ∈ L, s < (z * (starRingEnd ℂ) u).re) :
      ∃ g, AnalyticOnNhd ℂ g (S ×ˢ (univ : Set ℂ)) ∧
        ∀ p ∈ K ×ˢ L, ‖edge γ l r p - g p‖ < η := by
    obtain ⟨center, hc⟩ := exists_center_of_separated_line hL hline hside
    exact exists_edge_approximation hS hK hKS hL hLn hf hγ hlr hγW hc hη
  let bottom (t : ℝ) := (t : ℂ) + c * I
  let top (t : ℝ) := (t : ℂ) + d * I
  let right (t : ℝ) := (b : ℂ) + t * I
  let left (t : ℝ) := (a : ℂ) + t * I
  have hhor (y : ℝ) (hy : y ∈ Icc c d) :
      MapsTo (fun t : ℝ => (t : ℂ) + y * I) (Icc a b) (Icc a b ×ℂ Icc c d) :=
    fun _ ht => by simpa [mem_reProdIm, mul_re, mul_im] using And.intro ht hy
  have hvert (x : ℝ) (hx : x ∈ Icc a b) :
      MapsTo (fun t : ℝ => (x : ℂ) + t * I) (Icc c d) (Icc a b ×ℂ Icc c d) :=
    fun _ ht => by simpa [mem_reProdIm, mul_re, mul_im] using And.intro hx ht
  obtain ⟨gb, hgb, eb⟩ := happ (γ := bottom) (by dsimp [bottom]; fun_prop) hab
    (hhor c ⟨le_rfl, hcd⟩) I c
    (fun t _ => by simp [bottom, mul_re, mul_im])
    (fun z hz => by simpa [mul_re] using (hLsub hz).2.1)
  obtain ⟨gt, hgt, et⟩ := happ (γ := top) (by dsimp [top]; fun_prop) hab
    (hhor d ⟨hcd, le_rfl⟩) (-I) (-d)
    (fun t _ => by simp [top, mul_re, mul_im])
    (fun z hz => by simpa [mul_re] using neg_lt_neg (hLsub hz).2.2)
  obtain ⟨gr, hgr, er⟩ := happ (γ := right) (by dsimp [right]; fun_prop) hcd
    (hvert b ⟨hab, le_rfl⟩) (-1) (-b)
    (fun t _ => by simp [right, mul_re])
    (fun z hz => by simpa using neg_lt_neg (hLsub hz).1.2)
  obtain ⟨gl, hgl, el⟩ := happ (γ := left) (by dsimp [left]; fun_prop) hcd
    (hvert a ⟨le_rfl, hab⟩) 1 a
    (fun t _ => by simp [left, mul_re])
    (fun z hz => by simpa using (hLsub hz).1.1)
  refine ⟨fun p => D⁻¹ * (gb p - gt p + I * gr p - I * gl p), ?_, ?_⟩
  · intro p hp
    exact analyticAt_const.mul ((((hgb p hp).sub (hgt p hp)).add
      (analyticAt_const.mul (hgr p hp))).sub (analyticAt_const.mul (hgl p hp)))
  · intro p hp
    have h : AnalyticOnNhd ℂ (fun w => f (p.1, w)) (Icc a b ×ℂ Icc c d) :=
      fun w hw => (hf (p.1, w) ⟨hKS hp.1, hw⟩).comp (analyticAt_const.prod analyticAt_id)
    have hc := rectangleBoundaryIntegral_cauchyFormula h (hLsub hp.2)
    change edge bottom a b p - edge top a b p + I * edge right c d p - I * edge left c d p =
      D * f p at hc
    have heq : f p - D⁻¹ * (gb p - gt p + I * gr p - I * gl p) =
        D⁻¹ * ((edge bottom a b p - gb p) - (edge top a b p - gt p) +
          I * (edge right c d p - gr p) - I * (edge left c d p - gl p)) := by
      have hfp := congrArg (D⁻¹ * ·) hc
      rw [← mul_assoc, inv_mul_cancel₀ hD, one_mul] at hfp
      linear_combination -hfp
    rw [heq, norm_mul]
    have hsum : ‖(edge bottom a b p - gb p) - (edge top a b p - gt p) +
          I * (edge right c d p - gr p) - I * (edge left c d p - gl p)‖ ≤ 4 * η := by
      refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      rw [norm_mul, norm_mul, norm_I, one_mul, one_mul]
      have hh := norm_sub_le (edge bottom a b p - gb p) (edge top a b p - gt p)
      linarith only [hh, (eb p hp).le, (et p hp).le, (er p hp).le, (el p hp).le]
    refine (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans_lt ?_
    have hηeq : 4 * (‖D⁻¹‖ + 1) * η = ε := by
      dsimp [η]
      rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
    nlinarith only [hηeq, hη]

end Langlands.Analysis.SeveralComplex
