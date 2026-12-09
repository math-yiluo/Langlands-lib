import Langlands.Analysis.ConvergentPowerSeries.Eval

/-!
# Convergent power series define analytic germs

A convergent power series `F = ∑ a_α X^α` in finitely many variables defines a formal
multilinear series whose `k`-th term is the homogeneous part `∑_{|α| = k} a_α X^α`, written as
a sum of products of coordinate projections. Its sum is the evaluation `eval F`, which is
therefore analytic at the origin. Conversely the homogeneous parts of `F` can be recovered from
the function `eval F` near the origin, so a convergent power series whose evaluation vanishes
near the origin is zero. Evaluation is additive and multiplicative as germs at the origin.
-/

open scoped ENNReal NNReal Topology
open MvPowerSeries Finset Filter

namespace Langlands.Analysis.ConvergentPowerSeries

variable {σ : Type*} [Fintype σ]

/-! ### Exponents of a given total degree -/

open Classical in
/-- The exponents of total degree `k`. -/
noncomputable def degreeFinset (σ : Type*) [Fintype σ] (k : ℕ) : Finset (σ →₀ ℕ) :=
  Finset.finsuppAntidiag Finset.univ k

theorem mem_degreeFinset {k : ℕ} {α : σ →₀ ℕ} : α ∈ degreeFinset σ k ↔ α.degree = k := by
  simp [degreeFinset, mem_finsuppAntidiag, Finsupp.degree_eq_sum]

theorem coe_degreeFinset (k : ℕ) :
    (degreeFinset σ k : Set (σ →₀ ℕ)) = (fun α : σ →₀ ℕ => α.degree) ⁻¹' {k} := by
  ext α
  simp [mem_degreeFinset]

/-- An absolutely summable family indexed by exponents can be summed degree by degree. -/
theorem hasSum_sum_degreeFinset {a : (σ →₀ ℕ) → ℂ} {s : ℂ} (h : HasSum a s) :
    HasSum (fun k => ∑ α ∈ degreeFinset σ k, a α) s := by
  have := h.tsum_fiberwise (fun α : σ →₀ ℕ => α.degree)
  convert this using 2 with k
  rw [← coe_degreeFinset, Finset.tsum_subtype']

/-! ### Tuples of variables -/

/-- The exponent recording how often each variable occurs in the tuple `s`. -/
noncomputable def tupleExponent {k : ℕ} (s : Fin k → σ) : σ →₀ ℕ :=
  ∑ j, Finsupp.single (s j) 1

omit [Fintype σ] in
theorem tupleExponent_succ {k : ℕ} (s : Fin (k + 1) → σ) :
    tupleExponent s = Finsupp.single (s 0) 1 + tupleExponent fun j => s j.succ := by
  simp [tupleExponent, Fin.sum_univ_succ]

theorem prod_tuple_eq_monomialValue (z : σ → ℂ) {k : ℕ} (s : Fin k → σ) :
    ∏ j, z (s j) = monomialValue z (tupleExponent s) := by
  classical
  induction k with
  | zero => simp [tupleExponent]
  | succ k ih =>
    rw [Fin.prod_univ_succ, tupleExponent_succ, monomialValue_add, monomialValue_single, pow_one,
      ih]

omit [Fintype σ] in
theorem exists_tupleExponent_eq (k : ℕ) (α : σ →₀ ℕ) (hα : α.degree = k) :
    ∃ s : Fin k → σ, tupleExponent s = α := by
  classical
  induction k generalizing α with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [(Finsupp.degree_eq_zero_iff α).mp hα]
    simp [tupleExponent]
  | succ k ih =>
    have hne : α ≠ 0 := by
      rintro rfl
      simp at hα
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
    have hle : Finsupp.single i 1 ≤ α := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr (by simpa using hi)
    have hsplit : α = Finsupp.single i 1 + (α - Finsupp.single i 1) :=
      (add_tsub_cancel_of_le hle).symm
    have hdeg : (α - Finsupp.single i 1).degree = k := by
      have := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single] at this
      omega
    obtain ⟨s, hs⟩ := ih _ hdeg
    refine ⟨Fin.cons i s, ?_⟩
    rw [tupleExponent_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hs, ← hsplit]

/-- A tuple of variables in which each variable occurs as often as prescribed by `α`. -/
noncomputable def exponentTuple {k : ℕ} (α : σ →₀ ℕ) (hα : α.degree = k) : Fin k → σ :=
  Classical.choose (exists_tupleExponent_eq k α hα)

omit [Fintype σ] in
theorem tupleExponent_exponentTuple {k : ℕ} (α : σ →₀ ℕ) (hα : α.degree = k) :
    tupleExponent (exponentTuple α hα) = α :=
  Classical.choose_spec (exists_tupleExponent_eq k α hα)

/-- The continuous multilinear map `(v_j)_j ↦ ∏ j, v_j (s j)`. -/
noncomputable def tupleMonomial {k : ℕ} (s : Fin k → σ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => σ → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap
    fun j => ContinuousLinearMap.proj (s j)

omit [Fintype σ] in
theorem tupleMonomial_apply {k : ℕ} (s : Fin k → σ) (v : Fin k → σ → ℂ) :
    tupleMonomial s v = ∏ j, v j (s j) := by
  simp [tupleMonomial]

theorem norm_tupleMonomial_le {k : ℕ} (s : Fin k → σ) : ‖tupleMonomial s‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  rw [tupleMonomial_apply, norm_prod, one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => norm_le_pi_norm (v j) (s j)

/-! ### The formal multilinear series of a power series -/

/-- The formal multilinear series of `F`: its `k`-th term is the homogeneous part of degree `k`
of `F`, written as a combination of products of coordinates. -/
noncomputable def toFormalMultilinearSeries (F : MvPowerSeries σ ℂ) :
    FormalMultilinearSeries ℂ (σ → ℂ) ℂ := fun k =>
  ∑ α ∈ (degreeFinset σ k).attach,
    coeff α.1 F • tupleMonomial (exponentTuple α.1 (mem_degreeFinset.mp α.2))

theorem toFormalMultilinearSeries_apply_diag (F : MvPowerSeries σ ℂ) (k : ℕ) (y : σ → ℂ) :
    toFormalMultilinearSeries F k (fun _ => y) =
      ∑ α ∈ degreeFinset σ k, coeff α F * monomialValue y α := by
  simp only [toFormalMultilinearSeries, _root_.sum_apply, _root_.smul_apply, tupleMonomial_apply,
    prod_tuple_eq_monomialValue,
    tupleExponent_exponentTuple, smul_eq_mul]
  exact Finset.sum_attach (degreeFinset σ k) fun α => coeff α F * monomialValue y α

theorem nnnorm_toFormalMultilinearSeries_le (F : MvPowerSeries σ ℂ) (k : ℕ) :
    ‖toFormalMultilinearSeries F k‖₊ ≤ ∑ α ∈ degreeFinset σ k, ‖coeff α F‖₊ := by
  refine (nnnorm_sum_le _ _).trans ?_
  rw [← Finset.sum_attach (degreeFinset σ k) fun α => ‖coeff α F‖₊]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [nnnorm_smul]
  calc ‖coeff α.1 F‖₊ * ‖tupleMonomial (exponentTuple α.1 (mem_degreeFinset.mp α.2))‖₊
      ≤ ‖coeff α.1 F‖₊ * 1 := by
        gcongr
        exact_mod_cast norm_tupleMonomial_le _
    _ = ‖coeff α.1 F‖₊ := mul_one _

theorem monoWeight_const (ρ : ℝ≥0) (α : σ →₀ ℕ) :
    monoWeight (fun _ => ρ) α = ρ ^ α.degree := by
  simp [monoWeight, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]

theorem exists_pos_le_radii (r : σ → ℝ≥0) (hr : ∀ i, 0 < r i) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ i, ρ ≤ r i := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min r
    exact ⟨r i₀, hr i₀, hi₀⟩

theorem polydisc_mem_nhds {r : σ → ℝ≥0} (hr : ∀ i, 0 < r i) : polydisc r ∈ 𝓝 (0 : σ → ℂ) := by
  obtain ⟨ρ, hρ, hρr⟩ := exists_pos_le_radii r hr
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (show (0 : ℝ) < ρ from hρ)) ?_
  intro z hz i
  rw [Metric.mem_ball, dist_zero_right] at hz
  have : ‖z i‖ ≤ ρ := (norm_le_pi_norm z i).trans hz.le
  exact (show ‖z i‖₊ ≤ ρ from this).trans (hρr i)

theorem hasFPowerSeriesOnBall_eval {r : σ → ℝ≥0} {F : MvPowerSeries σ ℂ} (hFr : pnorm r F ≠ ⊤)
    {ρ : ℝ≥0} (hρ : 0 < ρ) (hρr : ∀ i, ρ ≤ r i) :
    HasFPowerSeriesOnBall (eval F) (toFormalMultilinearSeries F) 0 ρ where
  r_le := by
    refine FormalMultilinearSeries.le_radius_of_bound_nnreal _ (pnorm r F).toNNReal fun k => ?_
    have hbound : ((‖toFormalMultilinearSeries F k‖₊ * ρ ^ k : ℝ≥0) : ℝ≥0∞) ≤ pnorm r F := by
      calc ((‖toFormalMultilinearSeries F k‖₊ * ρ ^ k : ℝ≥0) : ℝ≥0∞)
          ≤ ((∑ α ∈ degreeFinset σ k, ‖coeff α F‖₊ * monoWeight r α : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.coe_le_coe]
            refine (mul_le_mul_of_nonneg_right (nnnorm_toFormalMultilinearSeries_le F k)
              zero_le).trans ?_
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun α hα => ?_
            rw [← mem_degreeFinset.mp hα, ← monoWeight_const]
            exact mul_le_mul_of_nonneg_left (monoWeight_mono (fun i => hρr i) α) zero_le
        _ = ∑ α ∈ degreeFinset σ k, ((‖coeff α F‖₊ * monoWeight r α : ℝ≥0) : ℝ≥0∞) :=
            ENNReal.ofNNReal_finsetSum _ _
        _ ≤ pnorm r F := ENNReal.sum_le_tsum _
    simpa using ENNReal.toNNReal_mono hFr hbound
  r_pos := ENNReal.coe_pos.mpr hρ
  hasSum := by
    intro y hy
    rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, enorm_eq_nnnorm,
      ENNReal.coe_lt_coe] at hy
    have hyr : y ∈ polydisc r := fun i =>
      ((nnnorm_le_pi_nnnorm y i).trans hy.le).trans (hρr i)
    rw [zero_add]
    simp_rw [toFormalMultilinearSeries_apply_diag]
    exact hasSum_sum_degreeFinset (hasSum_eval hFr hyr)

theorem IsConvergent.hasFPowerSeriesAt {F : MvPowerSeries σ ℂ} (hF : IsConvergent F) :
    HasFPowerSeriesAt (eval F) (toFormalMultilinearSeries F) 0 := by
  obtain ⟨r, hr, hFr⟩ := hF
  obtain ⟨ρ, hρ, hρr⟩ := exists_pos_le_radii r hr
  exact ⟨ρ, hasFPowerSeriesOnBall_eval hFr hρ hρr⟩

theorem IsConvergent.analyticAt {F : MvPowerSeries σ ℂ} (hF : IsConvergent F) :
    AnalyticAt ℂ (eval F) 0 :=
  hF.hasFPowerSeriesAt.analyticAt

theorem monomialValue_eq_prod (z : σ → ℂ) (d : σ →₀ ℕ) :
    monomialValue z d = d.prod fun i e => z i ^ e :=
  (Finsupp.prod_fintype _ _ fun _ => pow_zero _).symm

/-- A convergent power series whose evaluation vanishes near the origin is zero. -/
theorem IsConvergent.eq_zero_of_eval_eventuallyEq_zero {F : MvPowerSeries σ ℂ}
    (hF : IsConvergent F) (h : eval F =ᶠ[𝓝 0] 0) : F = 0 := by
  classical
  have hp0 : HasFPowerSeriesAt 0 (toFormalMultilinearSeries F) 0 := hF.hasFPowerSeriesAt.congr h
  ext α
  have hP : (∑ β ∈ degreeFinset σ α.degree, MvPolynomial.monomial β (coeff β F)) = 0 := by
    refine MvPolynomial.funext fun y => ?_
    have := hp0.apply_eq_zero α.degree y
    rw [toFormalMultilinearSeries_apply_diag] at this
    simpa [MvPolynomial.eval_monomial, monomialValue_eq_prod] using this
  have := congrArg (fun p : MvPolynomial σ ℂ => p.coeff α) hP
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at this
  rw [Finset.sum_ite_eq'] at this
  simpa [mem_degreeFinset] using this

theorem IsConvergent.eval_add_eventuallyEq {F G : MvPowerSeries σ ℂ} (hF : IsConvergent F)
    (hG : IsConvergent G) : eval (F + G) =ᶠ[𝓝 0] eval F + eval G := by
  obtain ⟨r, hr, hFr, hGr⟩ := hF.exists_common hG
  filter_upwards [polydisc_mem_nhds hr] with z hz
  exact eval_add hFr hGr hz

theorem IsConvergent.eval_mul_eventuallyEq {F G : MvPowerSeries σ ℂ} (hF : IsConvergent F)
    (hG : IsConvergent G) : eval (F * G) =ᶠ[𝓝 0] eval F * eval G := by
  obtain ⟨r, hr, hFr, hGr⟩ := hF.exists_common hG
  filter_upwards [polydisc_mem_nhds hr] with z hz
  exact eval_mul hFr hGr hz

theorem IsConvergent.eval_sub_eventuallyEq {F G : MvPowerSeries σ ℂ} (hF : IsConvergent F)
    (hG : IsConvergent G) : eval (F - G) =ᶠ[𝓝 0] eval F - eval G := by
  obtain ⟨r, hr, hFr, hGr⟩ := hF.exists_common hG
  filter_upwards [polydisc_mem_nhds hr] with z hz
  exact eval_sub hFr hGr hz

/-- Convergent power series with the same evaluation near the origin are equal. -/
theorem IsConvergent.eq_of_eval_eventuallyEq {F G : MvPowerSeries σ ℂ} (hF : IsConvergent F)
    (hG : IsConvergent G) (h : eval F =ᶠ[𝓝 0] eval G) : F = G := by
  have h0 : eval (F - G) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hF.eval_sub_eventuallyEq hG, h] with z hz hz'
    simp [hz, hz']
  exact sub_eq_zero.mp ((hF.add hG.neg).eq_zero_of_eval_eventuallyEq_zero (by
    simpa [sub_eq_add_neg] using h0))

end Langlands.Analysis.ConvergentPowerSeries
