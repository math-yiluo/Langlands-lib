import Langlands.Analysis.ConvergentPowerSeries.Taylor

/-!
# Renaming variables and linear changes of coordinates

Renaming the variables of a convergent power series along an embedding, or killing the
variables outside the range of an embedding, keeps it convergent.

For a continuous linear map `A`, `linComp A F` is the convergent power series of `z ↦ F (A z)`,
obtained from the Taylor expansion of this analytic function at the origin. It is additive,
multiplicative and compatible with composition of linear maps.

Finally, a nonzero convergent power series becomes *regular* in a chosen variable `X i` after a
shear `z ↦ z + z i • c` with `c i = 0`: some coefficient of a pure power of `X i` is nonzero.
This is the classical preparation for the Weierstrass theorems; the proof restricts the series to
complex lines through the origin and uses the identity theorem twice.
-/

open scoped ENNReal NNReal Topology
open MvPowerSeries Filter

namespace Langlands.Analysis.ConvergentPowerSeries

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-! ### Renaming variables along an embedding -/

theorem monoWeight_eq_prod (r : σ → ℝ≥0) (d : σ →₀ ℕ) :
    monoWeight r d = d.prod fun i k => r i ^ k :=
  (Finsupp.prod_fintype d _ fun _ => pow_zero _).symm

theorem monoWeight_embDomain (r : τ → ℝ≥0) (e : σ ↪ τ) (y : σ →₀ ℕ) :
    monoWeight r (Finsupp.embDomain e y) = monoWeight (r ∘ e) y := by
  rw [monoWeight_eq_prod, monoWeight_eq_prod, Finsupp.prod_embDomain]
  rfl

theorem pnorm_rename (r : τ → ℝ≥0) (e : σ ↪ τ) (F : MvPowerSeries σ ℂ) :
    pnorm r (rename e F) = pnorm (r ∘ e) F := by
  unfold pnorm
  have hsupp : Function.support (fun x : τ →₀ ℕ =>
      ((‖coeff x (rename e F)‖₊ * monoWeight r x : ℝ≥0) : ℝ≥0∞)) ⊆
      Set.range (Finsupp.embDomain e) := by
    intro x hx
    by_contra hx'
    apply hx
    have h0 : coeff x (rename e F) = 0 := by
      refine coeff_rename_eq_zero _ _ fun ⟨y, hy⟩ => hx' ⟨y, ?_⟩
      rw [Finsupp.embDomain_eq_mapDomain]
      exact hy
    simp [h0]
  rw [← (Finsupp.embDomain_injective e).tsum_eq hsupp]
  simp only [coeff_embDomain_rename, monoWeight_embDomain]

theorem pnorm_killCompl_le (r : τ → ℝ≥0) (e : σ ↪ τ) (F : MvPowerSeries τ ℂ) :
    pnorm (r ∘ e) (killCompl e F) ≤ pnorm r F := by
  unfold pnorm
  refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective
    (Finsupp.embDomain_injective e) (fun d => ((‖coeff d F‖₊ * monoWeight r d : ℝ≥0) : ℝ≥0∞)))
  refine tsum_congr fun y => ?_
  simp only [coeff_killCompl, monoWeight_embDomain]

theorem isConvergent_rename (e : σ ↪ τ) {F : MvPowerSeries σ ℂ} (hF : IsConvergent F) :
    IsConvergent (rename e F) := by
  obtain ⟨r, hr, hFr⟩ := hF
  refine ⟨Function.extend e r 1, fun j => ?_, ?_⟩
  · by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact hr i
    · rw [Function.extend_apply' _ _ _ h]
      simp
  · rw [pnorm_rename]
    have : Function.extend e r 1 ∘ e = r := funext fun i => e.injective.extend_apply r 1 i
    rwa [this]

theorem isConvergent_killCompl (e : σ ↪ τ) {F : MvPowerSeries τ ℂ} (hF : IsConvergent F) :
    IsConvergent (killCompl e F) := by
  obtain ⟨r, hr, hFr⟩ := hF
  exact IsConvergent.of_le (fun i => hr (e i)) hFr (pnorm_killCompl_le r e F)

/-! ### Linear changes of coordinates -/

theorem IsConvergent.analyticAt_comp {F : MvPowerSeries σ ℂ} (hF : IsConvergent F)
    (A : (τ → ℂ) →L[ℂ] (σ → ℂ)) : AnalyticAt ℂ (eval F ∘ A) 0 :=
  hF.analyticAt.comp_of_eq (A.analyticAt 0) (map_zero A)

open Classical in
/-- The convergent power series of `z ↦ F (A z)` for a continuous linear map `A`; it is `0` if
`F` is not convergent. -/
noncomputable def linComp (A : (τ → ℂ) →L[ℂ] (σ → ℂ)) (F : MvPowerSeries σ ℂ) :
    MvPowerSeries τ ℂ :=
  if hF : IsConvergent F then (exists_isConvergent_of_analyticAt (hF.analyticAt_comp A)).choose
  else 0

theorem isConvergent_zero : IsConvergent (0 : MvPowerSeries σ ℂ) := by
  simpa using isConvergent_C (σ := σ) 0

theorem isConvergent_linComp (A : (τ → ℂ) →L[ℂ] (σ → ℂ)) (F : MvPowerSeries σ ℂ) :
    IsConvergent (linComp A F) := by
  unfold linComp
  split_ifs with hF
  · exact (exists_isConvergent_of_analyticAt (hF.analyticAt_comp A)).choose_spec.1
  · exact isConvergent_zero

theorem eval_linComp_eventuallyEq (A : (τ → ℂ) →L[ℂ] (σ → ℂ)) {F : MvPowerSeries σ ℂ}
    (hF : IsConvergent F) : ∀ᶠ z in 𝓝 0, eval (linComp A F) z = eval F (A z) := by
  have h := (exists_isConvergent_of_analyticAt (hF.analyticAt_comp A)).choose_spec.2
  unfold linComp
  rw [dite_eq_left hF]
  simpa using h

theorem eval_zero (z : σ → ℂ) : eval (0 : MvPowerSeries σ ℂ) z = 0 := by
  simpa using eval_C (σ := σ) 0 z

theorem eval_one (z : σ → ℂ) : eval (1 : MvPowerSeries σ ℂ) z = 1 := by
  simpa using eval_C (σ := σ) 1 z

theorem linComp_zero (A : (τ → ℂ) →L[ℂ] (σ → ℂ)) : linComp A (0 : MvPowerSeries σ ℂ) = 0 := by
  refine (isConvergent_linComp A _).eq_of_eval_eventuallyEq isConvergent_zero ?_
  filter_upwards [eval_linComp_eventuallyEq A isConvergent_zero] with z h
  rw [h, eval_zero, eval_zero]

theorem linComp_one (A : (τ → ℂ) →L[ℂ] (σ → ℂ)) : linComp A (1 : MvPowerSeries σ ℂ) = 1 := by
  have h1 : IsConvergent (1 : MvPowerSeries σ ℂ) := by simpa using isConvergent_C (σ := σ) 1
  have h1' : IsConvergent (1 : MvPowerSeries τ ℂ) := by simpa using isConvergent_C (σ := τ) 1
  refine (isConvergent_linComp A _).eq_of_eval_eventuallyEq h1' ?_
  filter_upwards [eval_linComp_eventuallyEq A h1] with z h
  rw [h, eval_one, eval_one]

theorem linComp_add (A : (τ → ℂ) →L[ℂ] (σ → ℂ)) {F G : MvPowerSeries σ ℂ}
    (hF : IsConvergent F) (hG : IsConvergent G) :
    linComp A (F + G) = linComp A F + linComp A G := by
  refine (isConvergent_linComp A _).eq_of_eval_eventuallyEq
    ((isConvergent_linComp A F).add (isConvergent_linComp A G)) ?_
  have hA := A.continuous.tendsto' 0 0 (map_zero A)
  filter_upwards [eval_linComp_eventuallyEq A (hF.add hG),
    (isConvergent_linComp A F).eval_add_eventuallyEq (isConvergent_linComp A G),
    eval_linComp_eventuallyEq A hF, eval_linComp_eventuallyEq A hG,
    hA.eventually (hF.eval_add_eventuallyEq hG)] with z h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]

theorem linComp_mul (A : (τ → ℂ) →L[ℂ] (σ → ℂ)) {F G : MvPowerSeries σ ℂ}
    (hF : IsConvergent F) (hG : IsConvergent G) :
    linComp A (F * G) = linComp A F * linComp A G := by
  refine (isConvergent_linComp A _).eq_of_eval_eventuallyEq
    ((isConvergent_linComp A F).mul (isConvergent_linComp A G)) ?_
  have hA := A.continuous.tendsto' 0 0 (map_zero A)
  filter_upwards [eval_linComp_eventuallyEq A (hF.mul hG),
    (isConvergent_linComp A F).eval_mul_eventuallyEq (isConvergent_linComp A G),
    eval_linComp_eventuallyEq A hF, eval_linComp_eventuallyEq A hG,
    hA.eventually (hF.eval_mul_eventuallyEq hG)] with z h1 h2 h3 h4 h5
  rw [h1, h2, Pi.mul_apply, h3, h4, h5, Pi.mul_apply]

theorem linComp_linComp {υ : Type*} [Fintype υ] (A : (τ → ℂ) →L[ℂ] (σ → ℂ))
    (B : (υ → ℂ) →L[ℂ] (τ → ℂ)) {F : MvPowerSeries σ ℂ} (hF : IsConvergent F) :
    linComp B (linComp A F) = linComp (A.comp B) F := by
  refine (isConvergent_linComp B _).eq_of_eval_eventuallyEq (isConvergent_linComp _ F) ?_
  have hB := B.continuous.tendsto' 0 0 (map_zero B)
  filter_upwards [eval_linComp_eventuallyEq B (isConvergent_linComp A F),
    eval_linComp_eventuallyEq (A.comp B) hF,
    hB.eventually (eval_linComp_eventuallyEq A hF)] with z h1 h2 h3
  rw [h1, h2, h3, ContinuousLinearMap.comp_apply]

theorem linComp_id {F : MvPowerSeries σ ℂ} (hF : IsConvergent F) :
    linComp (ContinuousLinearMap.id ℂ (σ → ℂ)) F = F := by
  refine (isConvergent_linComp _ _).eq_of_eval_eventuallyEq hF ?_
  filter_upwards [eval_linComp_eventuallyEq (ContinuousLinearMap.id ℂ _) hF] with z h
  rw [h, ContinuousLinearMap.id_apply]

/-- `linComp A` as a ring homomorphism between rings of convergent power series. -/
noncomputable def linCompHom (A : (τ → ℂ) →L[ℂ] (σ → ℂ)) :
    convergentSubalgebra σ →+* convergentSubalgebra τ where
  toFun F := ⟨linComp A F, isConvergent_linComp A F⟩
  map_one' := Subtype.ext (linComp_one A)
  map_mul' F G := Subtype.ext
    (linComp_mul A (mem_convergentSubalgebra.mp F.2) (mem_convergentSubalgebra.mp G.2))
  map_zero' := Subtype.ext (linComp_zero A)
  map_add' F G := Subtype.ext
    (linComp_add A (mem_convergentSubalgebra.mp F.2) (mem_convergentSubalgebra.mp G.2))

@[simp]
theorem coe_linCompHom (A : (τ → ℂ) →L[ℂ] (σ → ℂ)) (F : convergentSubalgebra σ) :
    (linCompHom A F : MvPowerSeries τ ℂ) = linComp A F :=
  rfl

/-! ### Shears and regularity -/

/-- The shear `z ↦ z + z i • c`. -/
noncomputable def shear (i : σ) (c : σ → ℂ) : (σ → ℂ) →L[ℂ] (σ → ℂ) :=
  ContinuousLinearMap.id ℂ (σ → ℂ) + (ContinuousLinearMap.proj i).smulRight c

omit [Fintype σ] in
theorem shear_apply (i : σ) (c z : σ → ℂ) : shear i c z = z + z i • c := by
  simp [shear]

omit [Fintype σ] in
theorem shear_comp_shear_neg {i : σ} {c : σ → ℂ} (hc : c i = 0) :
    (shear i c).comp (shear i (-c)) = ContinuousLinearMap.id ℂ (σ → ℂ) := by
  refine ContinuousLinearMap.ext fun z => funext fun j => ?_
  simp only [ContinuousLinearMap.comp_apply, shear_apply, ContinuousLinearMap.id_apply,
    Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hc]
  ring

/-- The shear by `-c` undoes the shear by `c` on convergent power series, when `c i = 0`. -/
theorem linComp_shear_neg_linComp_shear {i : σ} {c : σ → ℂ} (hc : c i = 0)
    {F : MvPowerSeries σ ℂ} (hF : IsConvergent F) :
    linComp (shear i (-c)) (linComp (shear i c) F) = F := by
  rw [linComp_linComp _ _ hF, shear_comp_shear_neg hc, linComp_id hF]

/-- A power series all of whose coefficients at pure powers of `X i` vanish evaluates to zero on
the `i`-th coordinate axis. -/
theorem eval_smul_single_eq_zero [DecidableEq σ] {G : MvPowerSeries σ ℂ} (i : σ)
    (hG : ∀ k, coeff (Finsupp.single i k) G = 0) (t : ℂ) :
    eval G (t • Pi.single i 1) = 0 := by
  unfold eval
  refine (tsum_congr fun d => ?_).trans tsum_zero
  by_cases hd : d = Finsupp.single i (d i)
  · rw [hd, hG, zero_mul]
  · have : ∃ j, j ≠ i ∧ d j ≠ 0 := by
      by_contra h
      push Not at h
      apply hd
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · rw [h j hj]
        simp [Ne.symm hj]
    obtain ⟨j, hji, hdj⟩ := this
    rw [monomialValue, Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    simp [hji, hdj]

/-- A nonzero convergent power series becomes regular in the variable `X i` after a shear
`z ↦ z + z i • c` with `c i = 0`: its coefficients at `X i ^ k` vanish for `k < a` and not for
`k = a`. -/
theorem exists_shear_regular {F : MvPowerSeries σ ℂ} (hF : IsConvergent F) (hF0 : F ≠ 0)
    (i : σ) :
    ∃ c : σ → ℂ, c i = 0 ∧ ∃ a : ℕ,
      (∀ k < a, coeff (Finsupp.single i k) (linComp (shear i c) F) = 0) ∧
      coeff (Finsupp.single i a) (linComp (shear i c) F) ≠ 0 := by
  classical
  suffices h : ∃ c : σ → ℂ, c i = 0 ∧
      ∃ k, coeff (Finsupp.single i k) (linComp (shear i c) F) ≠ 0 by
    obtain ⟨c, hc, hk⟩ := h
    refine ⟨c, hc, Nat.find hk, fun k hk' => ?_, Nat.find_spec hk⟩
    by_contra h'
    exact Nat.find_min hk hk' h'
  by_contra hcon
  push Not at hcon
  apply hF0
  refine hF.eq_zero_of_eval_eventuallyEq_zero ?_
  obtain ⟨r, hr, hFr⟩ := id hF
  obtain ⟨ρ, hρ, hρr⟩ := exists_pos_le_radii r hr
  have hρ' : (0 : ℝ) < ρ := hρ
  have hball := hasFPowerSeriesOnBall_eval hFr hρ hρr
  have hAn : AnalyticOnNhd ℂ (eval F) (Metric.ball 0 ρ) := fun z hz =>
    hball.analyticAt_of_mem (by rwa [Metric.eball_coe])
  -- `eval F` vanishes at the points of the ball with nonzero `i`-th coordinate
  have hstep : ∀ z ∈ Metric.ball (0 : σ → ℂ) ρ, z i ≠ 0 → eval F z = 0 := by
    intro z hz hzi
    set c : σ → ℂ := (z i)⁻¹ • z - Pi.single i 1 with hc_def
    have hci : c i = 0 := by simp [hc_def, hzi]
    set w : σ → ℂ := Pi.single i 1 + c with hw_def
    have hw : w = (z i)⁻¹ • z := by simp [hw_def, hc_def]
    set L : ℂ →L[ℂ] (σ → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight w with hL_def
    have hL : ∀ t, L t = t • w := fun t => by simp [hL_def]
    set U : Set ℂ := L ⁻¹' Metric.ball 0 ρ with hU_def
    have hU : IsPreconnected U :=
      ((convex_ball (0 : σ → ℂ) ρ).linear_preimage
        ((L : ℂ →ₗ[ℂ] (σ → ℂ)).restrictScalars ℝ)).isPreconnected
    have h0U : (0 : ℂ) ∈ U := by simp [hU_def, hρ']
    have hzU : z i ∈ U := by
      have : L (z i) = z := by rw [hL, hw, smul_smul, mul_inv_cancel₀ hzi, one_smul]
      simpa [hU_def, this] using hz
    have hgAn : AnalyticOnNhd ℂ (eval F ∘ L) U := fun t ht => (hAn _ ht).comp (L.analyticAt t)
    have hg0 : eval F ∘ L =ᶠ[𝓝 0] 0 := by
      set P : ℂ →L[ℂ] (σ → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single i 1)
        with hP_def
      have hP : ∀ t, P t = t • Pi.single i 1 := fun t => by simp [hP_def]
      filter_upwards [(P.continuous.tendsto' 0 0 (map_zero P)).eventually
        (eval_linComp_eventuallyEq (shear i c) hF)] with t ht
      have hPt : shear i c (P t) = L t := by
        rw [shear_apply, hP, hL, hw_def]
        simp [smul_add]
      rw [Function.comp_apply, ← hPt, ← ht, hP, Pi.zero_apply]
      exact eval_smul_single_eq_zero i (hcon c hci) t
    have := hgAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h0U hg0 hzU
    have hLz : L (z i) = z := by rw [hL, hw, smul_smul, mul_inv_cancel₀ hzi, one_smul]
    simpa [hLz] using this
  -- by the identity theorem, `eval F` vanishes on the whole ball
  have hall : Set.EqOn (eval F) 0 (Metric.ball 0 ρ) := by
    set z₀ : σ → ℂ := Pi.single i ((ρ : ℂ) / 2) with hz₀_def
    have hz₀ : z₀ ∈ Metric.ball (0 : σ → ℂ) ρ := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hρ']
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [hz₀_def, Pi.single_eq_same, norm_div, Complex.norm_real, Complex.norm_ofNat,
          Real.norm_eq_abs, abs_of_pos hρ']
        linarith
      · simp [hz₀_def, hj, hρ']
    refine hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected hz₀ ?_
    have h1 : Metric.ball (0 : σ → ℂ) ρ ∈ 𝓝 z₀ := Metric.isOpen_ball.mem_nhds hz₀
    have h2 : {z : σ → ℂ | z i ≠ 0} ∈ 𝓝 z₀ :=
      (isOpen_ne_fun (continuous_apply i) continuous_const).mem_nhds
        (by simp [hz₀_def, hρ.ne'])
    filter_upwards [h1, h2] with z hz hzi
    exact hstep z hz hzi
  filter_upwards [Metric.ball_mem_nhds (0 : σ → ℂ) hρ'] with z hz
  exact hall hz

end Langlands.Analysis.ConvergentPowerSeries
