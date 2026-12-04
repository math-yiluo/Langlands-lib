import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Schwarz's lemma for functions vanishing to high order

A holomorphic function on a closed ball whose power series at the centre has vanishing
diagonal terms below order `n` is bounded by its supremum on the ball times the `n`-th
power of the relative distance to the centre. The diagonal term of order `m` of a power
series in finitely many complex variables is a homogeneous polynomial of degree `m`. -/

noncomputable section

open Filter Function Metric Topology

set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex

/-- Schwarz's lemma of order `n` on the closed unit disc: if the power series of `g` at the
origin has no terms of order below `n`, then `‖g λ‖ ≤ M * ‖λ‖ ^ n` on the closed unit disc,
where `M` bounds `‖g‖` on the unit circle. -/
theorem norm_le_mul_norm_pow_of_hasSum {g : ℂ → ℂ} {a : ℕ → ℂ} {n : ℕ} {M : ℝ}
    (hs : ∀ᶠ μ in 𝓝 (0 : ℂ), HasSum (fun m => μ ^ m • a m) (g μ))
    (ha : ∀ m < n, a m = 0) (hd : DifferentiableOn ℂ g (closedBall 0 1))
    (hM : ∀ μ ∈ sphere (0 : ℂ) 1, ‖g μ‖ ≤ M) {μ : ℂ} (hμ : ‖μ‖ ≤ 1) :
    ‖g μ‖ ≤ M * ‖μ‖ ^ n := by
  have hp : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hs] with z hz
    simpa only [FormalMultilinearSeries.coeff_ofScalars, zero_add] using hz
  set h := (swap dslope (0 : ℂ))^[n] g with hh
  have hfac : ∀ z, z ^ n • h z = g z := by
    intro z
    have := pow_sub_smul_iterate_dslope_of_zero (f := g) (a := 0) n (fun k hk => ?_) z
    · simpa using this
    rw [← (hp.has_fpower_series_iterate_dslope_fslope k).coeff_zero 1,
      ← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_iterate_fslope, zero_add,
      FormalMultilinearSeries.coeff_ofScalars, ha k hk]
  have hball : closedBall (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := closedBall_mem_nhds 0 one_pos
  have hdiff : ∀ k, DifferentiableOn ℂ ((swap dslope (0 : ℂ))^[k] g) (closedBall 0 1) := by
    intro k
    induction k with
    | zero => exact hd
    | succ k ih =>
      rw [iterate_succ_apply']
      exact (Complex.differentiableOn_dslope hball).mpr ih
  have hcl : DiffContOnCl ℂ h (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 one_ne_zero]
    exact hdiff n
  have hbound : ‖h μ‖ ≤ M := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl (fun z hz => ?_) ?_
    · rw [frontier_ball 0 one_ne_zero] at hz
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hgz : ‖g z‖ = ‖h z‖ := by
        rw [← hfac z, norm_smul, norm_pow, hz1, one_pow, one_mul]
      rw [← hgz]
      exact hM z (by simpa using hz1)
    · rw [closure_ball 0 one_ne_zero]
      simpa using hμ
  rw [← hfac μ, norm_smul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hbound (pow_nonneg (norm_nonneg μ) n)

/-- Schwarz's lemma of order `n` along complex lines: if `F` is analytic on the closed ball
`closedBall c R` and its iterated derivatives of order below `n` at `c` vanish on diagonals,
then `‖F w‖ ≤ M * (‖w - c‖ / R) ^ n` on the closed ball, where `M` bounds `‖F‖` on the
sphere of radius `R` around `c`. -/
theorem norm_le_mul_div_pow_of_iteratedFDeriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : E → ℂ} {c : E} {R : ℝ} (hR : 0 < R)
    (hF : ∀ y ∈ closedBall c R, AnalyticAt ℂ F y) {n : ℕ} (hn : n ≠ 0)
    (hvan : ∀ m < n, ∀ v : E, iteratedFDeriv ℂ m F c (fun _ => v) = 0) {M : ℝ}
    (hM : ∀ y ∈ sphere c R, ‖F y‖ ≤ M) {w : E} (hw : w ∈ closedBall c R) :
    ‖F w‖ ≤ M * (‖w - c‖ / R) ^ n := by
  rcases eq_or_ne w c with rfl | hwc
  · have h0 := hvan 0 (Nat.pos_of_ne_zero hn) 0
    rw [iteratedFDeriv_zero_apply] at h0
    simp [h0, zero_pow hn]
  set d := ‖w - c‖ with hd
  have hd0 : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hwc)
  have hdR : d ≤ R := by simpa [dist_eq_norm] using hw
  set v : E := ((R / d : ℝ) : ℂ) • (w - c) with hv
  have hvnorm : ‖v‖ = R := by
    rw [hv, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hR hd0),
      ← hd, div_mul_cancel₀ R hd0.ne']
  set g : ℂ → ℂ := fun μ => F (c + μ • v) with hg
  have hline : ∀ μ : ℂ, ‖μ‖ ≤ 1 → c + μ • v ∈ closedBall c R := by
    intro μ hμ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hvnorm]
    nlinarith [norm_nonneg μ]
  obtain ⟨p, r, hp⟩ := hF c (mem_closedBall_self hR.le)
  have hs : ∀ᶠ μ in 𝓝 (0 : ℂ), HasSum
      (fun m => μ ^ m • ((m.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ m F c (fun _ => v))) (g μ) := by
    have hcont : Continuous fun μ : ℂ => μ • v := continuous_id.smul continuous_const
    have hopen : IsOpen ((fun μ : ℂ => μ • v) ⁻¹' Metric.eball (0 : E) r) :=
      Metric.isOpen_eball.preimage hcont
    have h0 : (0 : ℂ) ∈ (fun μ : ℂ => μ • v) ⁻¹' Metric.eball (0 : E) r := by
      simpa using hp.r_pos
    filter_upwards [hopen.mem_nhds h0] with μ hμ
    have hsum := hp.hasSum_iteratedFDeriv (y := μ • v) hμ
    have hterm : ∀ m : ℕ, ((m.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ m F c (fun _ => μ • v)) =
        μ ^ m • ((m.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ m F c (fun _ => v)) := by
      intro m
      have hsm := (iteratedFDeriv ℂ m F c).map_smul_univ (fun _ => μ) (fun _ => v)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsm
      rw [hsm, smul_comm]
    simp only [hterm] at hsum
    exact hsum
  have ha : ∀ m < n, ((m.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ m F c (fun _ => v)) = 0 := by
    intro m hm
    rw [hvan m hm v, smul_zero]
  have hdiff : DifferentiableOn ℂ g (closedBall 0 1) := by
    intro μ hμ
    have hμ1 : ‖μ‖ ≤ 1 := by simpa using hμ
    have hA := (hF _ (hline μ hμ1)).differentiableAt
    exact (hA.comp μ ((differentiableAt_id.smul_const v).const_add c)).differentiableWithinAt
  have hMg : ∀ μ ∈ sphere (0 : ℂ) 1, ‖g μ‖ ≤ M := by
    intro μ hμ
    have hμ1 : ‖μ‖ = 1 := by simpa using hμ
    apply hM
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, hvnorm, hμ1, one_mul]
  set μ₀ : ℂ := ((d / R : ℝ) : ℂ) with hμ₀
  have hμ₀norm : ‖μ₀‖ = d / R := by
    rw [hμ₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hd0 hR)]
  have hμ₀1 : ‖μ₀‖ ≤ 1 := by
    rw [hμ₀norm]
    exact (div_le_one hR).mpr hdR
  have hgw : g μ₀ = F w := by
    simp only [hg, hv, hμ₀, smul_smul, ← Complex.ofReal_mul]
    rw [show d / R * (R / d) = 1 by field_simp, Complex.ofReal_one, one_smul, add_sub_cancel]
  have := norm_le_mul_norm_pow_of_hasSum hs ha hdiff hMg hμ₀1
  rwa [hgw, hμ₀norm] at this

/-- The polynomial `v ↦ q (v, …, v)` of a multilinear form `q` in `m` vectors of `Fin t → ℂ`. -/
def diagonalPolynomial (t m : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin m => Fin t → ℂ) ℂ →ₗ[ℂ] MvPolynomial (Fin t) ℂ where
  toFun q := ∑ r : Fin m → Fin t,
    MvPolynomial.C (q (fun i => Pi.single (r i) 1)) * ∏ i, MvPolynomial.X (r i)
  map_add' q q' := by
    simp only [add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a q := by
    simp only [smul_apply, smul_eq_mul, MvPolynomial.C_mul,
      RingHom.id_apply, Finset.smul_sum, MvPolynomial.smul_eq_C_mul, mul_assoc]

theorem eval_diagonalPolynomial {t m : ℕ}
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin m => Fin t → ℂ) ℂ) (v : Fin t → ℂ) :
    MvPolynomial.eval v (diagonalPolynomial t m q) = q (fun _ => v) := by
  have hv : v = ∑ l, v l • (Pi.single l 1 : Fin t → ℂ) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  classical
  rw [ContinuousMultilinearMap.map_sum]
  simp only [diagonalPolynomial, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show (fun i : Fin m => v (r i) • (Pi.single (r i) 1 : Fin t → ℂ)) =
      fun i => (fun i => v (r i)) i • (fun i => (Pi.single (r i) 1 : Fin t → ℂ)) i from rfl,
    ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

theorem isHomogeneous_diagonalPolynomial {t m : ℕ}
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin m => Fin t → ℂ) ℂ) :
    (diagonalPolynomial t m q).IsHomogeneous m := by
  apply MvPolynomial.IsHomogeneous.sum
  intro r _
  have h := (MvPolynomial.isHomogeneous_C (Fin t) (q (fun i => Pi.single (r i) 1))).mul
    (MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => MvPolynomial.X (r i)) (fun _ => 1)
      (fun i _ => MvPolynomial.isHomogeneous_X ℂ (r i)))
  simpa using h

end Langlands.Analysis.SeveralComplex
