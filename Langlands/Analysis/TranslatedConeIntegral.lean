import Langlands.Analysis.ConeIntegralPolynomialExponential

/-! # Polynomial exponential integrals over a translated simplicial cone

For the open simplicial cone `R₀ = region a w S 0` of the module
`Langlands.Analysis.ConeIntegralPolynomialExponential`, a polynomial function `p` of degree at
most `d` and a real-linear form `λ` whose real part is positive on the vectors
`u_i = coneEquiv S e_i`, the integral of `e^{λ} p` over the translate `t + R₀` is
`C · e^{λ(t)} ∑_r Q_r(t) N_r(λ)`, with polynomial functions `Q_r` of degree at most `d` and
rational functions `N_r(λ)` of the numbers `λ(u_i)` given by
`negativeOrthantRegularizedIntegral` (`exists_translatedCone_closedForm`). Since `coneEquiv S`
maps the open negative orthant onto `R₀`, each `u_i` is the negative of the generating ray `−u_i`
of `R₀`, and `Re λ(u_i) > 0` says that `Re λ` is negative on every generating ray, the convergence
condition of Lapid 2011, §4, Lemma 2, p.316. -/

noncomputable section

open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace Langlands.Analysis.ConeIntegral

open Langlands.Global (polynomialFunctions negativeOrthantRegularizedIntegral)
open Langlands.Analysis.PolyExpLimit (pol_mono)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {a w : ι → E →ₗ[ℝ] ℝ}

/-- The integral over a translated cone for a product of linear forms: for `p = ∏_j ℓ_j` and
`Re λ(u_i) > 0`, the function `1_{t + R₀} e^{λ} p` is integrable with integral
`C · e^{λ(t)} · RegInt(λ(u_·), genPoly ℓ S t)`. -/
theorem integral_translatedCone_prod (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S))
    (μ : Measure E) [μ.IsAddHaarMeasure] (S : Finset ι) {k : ℕ} (ℓ : Fin k → E →ₗ[ℝ] ℝ)
    (lam : E →ₗ[ℝ] ℂ) (t : E) (hz : ∀ i, 0 < (lam (coneEquiv hb S (bvec i))).re) :
    Integrable ({h | h - t ∈ region a w S 0}.indicator fun h =>
        Complex.exp (lam h) * ∏ j, ((ℓ j h : ℝ) : ℂ)) μ ∧
      ∫ h, {h | h - t ∈ region a w S 0}.indicator (fun h =>
          Complex.exp (lam h) * ∏ j, ((ℓ j h : ℝ) : ℂ)) h ∂μ =
        (changeConst μ (coneEquiv hb S) : ℂ) * Complex.exp (lam t) *
          negativeOrthantRegularizedIntegral (fun i => lam (coneEquiv hb S (bvec i)))
            (genPoly hb ℓ S t) := by
  let pt : E → ℂ := fun h' => ∏ j, ((ℓ j (t + h') : ℝ) : ℂ)
  let g : E → ℂ := (region a w S 0).indicator fun h' => Complex.exp (lam h') * pt h'
  have hP : ∀ c, pt (conePoint hb S 0 + coneEquiv hb S c) =
      MvPolynomial.eval (fun i => (c i : ℂ)) (genPoly hb ℓ S t) := by
    intro c
    rw [map_zero, zero_add, eval_genPoly]
  obtain ⟨hg, hge⟩ := integral_region hb μ S 0 lam pt (genPoly hb ℓ S t) hP hz
  have hF : ({h | h - t ∈ region a w S 0}.indicator fun h =>
      Complex.exp (lam h) * ∏ j, ((ℓ j h : ℝ) : ℂ)) =
      fun h => Complex.exp (lam t) * g (h - t) := by
    funext h
    by_cases hm : h - t ∈ region a w S 0
    · have hm' : h ∈ {h | h - t ∈ region a w S 0} := hm
      rw [Set.indicator_of_mem hm']
      change _ = Complex.exp (lam t) * (region a w S 0).indicator _ (h - t)
      rw [Set.indicator_of_mem hm]
      change _ = Complex.exp (lam t) *
        (Complex.exp (lam (h - t)) * ∏ j, ((ℓ j (t + (h - t)) : ℝ) : ℂ))
      rw [← mul_assoc, ← Complex.exp_add, ← map_add, add_sub_cancel]
    · have hm' : h ∉ {h | h - t ∈ region a w S 0} := hm
      rw [Set.indicator_of_notMem hm']
      change _ = Complex.exp (lam t) * (region a w S 0).indicator _ (h - t)
      rw [Set.indicator_of_notMem hm, mul_zero]
  rw [hF]
  refine ⟨(hg.comp_sub_right t).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self g t, hge, map_zero, map_zero,
    Complex.exp_zero]
  ring

/-- **Closed form of the integral over a translated cone.** For a polynomial function `p` of
degree at most `d` there are finitely many polynomial functions `Q_r` of degree at most `d` and
polynomials `R_r` such that for every real-linear `λ` with `Re λ(u_i) > 0` for the negatives
`u_i = coneEquiv S e_i` of the generating rays of `R₀` and every `t`, the function
`1_{t + R₀} e^{λ} p` is integrable and
`∫_{t + R₀} e^{λ} p = C · e^{λ(t)} ∑_r Q_r(t) · RegInt(λ(u_·), R_r)`. -/
theorem exists_translatedCone_closedForm (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S))
    (μ : Measure E) [μ.IsAddHaarMeasure] (S : Finset ι) {d : ℕ} {p : E → ℂ}
    (hp : p ∈ polynomialFunctions E d) :
    ∃ (σ : Type) (_ : Fintype σ) (Q : σ → E → ℂ) (R : σ → MvPolynomial ι ℂ),
      (∀ r, Q r ∈ polynomialFunctions E d) ∧
      ∀ (lam : E →ₗ[ℝ] ℂ) (t : E), (∀ i, 0 < (lam (coneEquiv hb S (bvec i))).re) →
        Integrable ({h | h - t ∈ region a w S 0}.indicator fun h =>
          Complex.exp (lam h) * p h) μ ∧
        ∫ h, {h | h - t ∈ region a w S 0}.indicator (fun h => Complex.exp (lam h) * p h) h ∂μ =
          (changeConst μ (coneEquiv hb S) : ℂ) * Complex.exp (lam t) *
            ∑ r, Q r t * negativeOrthantRegularizedIntegral
              (fun i => lam (coneEquiv hb S (bvec i))) (R r) := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, ℓ, rfl⟩ := hf
    refine ⟨Finset (Fin k), inferInstance, fun J t => ∏ j ∈ J, ((ℓ j t : ℝ) : ℂ),
      fun J => ∏ j ∈ Finset.univ \ J,
        ∑ i, MvPolynomial.C ((ℓ j (coneEquiv hb S (bvec i)) : ℝ) : ℂ) * MvPolynomial.X i,
      fun J => ?_, fun lam t hz => ?_⟩
    · refine pol_mono (le_trans ?_ hk) (prod_finset_mem_pol J ℓ)
      simpa using Finset.card_le_univ J
    · obtain ⟨hi, he⟩ := integral_translatedCone_prod hb μ S ℓ lam t hz
      refine ⟨hi, ?_⟩
      rw [he, negativeOrthantRegularizedIntegral_genPoly]
  | zero =>
    refine ⟨Empty, inferInstance, fun r => r.elim, fun r => r.elim, fun r => r.elim,
      fun lam t _ => ?_⟩
    have h0 : ({h | h - t ∈ region a w S 0}.indicator fun h =>
        Complex.exp (lam h) * (0 : E → ℂ) h) = 0 := by
      funext h
      simp
    rw [h0]
    refine ⟨integrable_zero _ _ _, ?_⟩
    simp
  | add f g _ _ hf hg =>
    obtain ⟨σ₁, _, Q₁, R₁, hQ₁, H₁⟩ := hf
    obtain ⟨σ₂, _, Q₂, R₂, hQ₂, H₂⟩ := hg
    refine ⟨σ₁ ⊕ σ₂, inferInstance, Sum.elim Q₁ Q₂, Sum.elim R₁ R₂, ?_, fun lam t hz => ?_⟩
    · rintro (r | r)
      · exact hQ₁ r
      · exact hQ₂ r
    · obtain ⟨i1, e1⟩ := H₁ lam t hz
      obtain ⟨i2, e2⟩ := H₂ lam t hz
      have hsplit : ({h | h - t ∈ region a w S 0}.indicator fun h =>
          Complex.exp (lam h) * (f + g) h) =
          ({h | h - t ∈ region a w S 0}.indicator fun h => Complex.exp (lam h) * f h) +
            ({h | h - t ∈ region a w S 0}.indicator fun h => Complex.exp (lam h) * g h) := by
        rw [← Set.indicator_add']
        congr 1
        funext h
        simp only [Pi.add_apply, mul_add]
      rw [hsplit]
      refine ⟨i1.add i2, ?_⟩
      simp only [Pi.add_apply]
      rw [integral_add i1 i2, e1, e2, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      ring
  | smul c f _ hf =>
    obtain ⟨σ₁, _, Q₁, R₁, hQ₁, H₁⟩ := hf
    refine ⟨σ₁, inferInstance, fun r => c • Q₁ r, R₁,
      fun r => Submodule.smul_mem _ c (hQ₁ r), fun lam t hz => ?_⟩
    obtain ⟨i1, e1⟩ := H₁ lam t hz
    have hsm : ({h | h - t ∈ region a w S 0}.indicator fun h =>
        Complex.exp (lam h) * (c • f) h) =
        fun h => c * ({h | h - t ∈ region a w S 0}.indicator
          (fun h => Complex.exp (lam h) * f h)) h := by
      funext h
      by_cases hm : h ∈ {h | h - t ∈ region a w S 0}
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
    rw [hsm]
    refine ⟨i1.const_mul c, ?_⟩
    rw [integral_const_mul, e1]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

/-- **Closed-form data for the integrals over the translates of a cone.** Nodes `node_r ∈ E`,
polynomial functions `Q_r` of degree at most `d` and polynomials `R_r` such that for every
polynomial function `p` of degree at most `d`, every `λ` with `Re λ(u_i) > 0` and every `t`,
`∫_{t + R₀} e^{λ} p = C e^{λ(t)} ∑_r p(node_r) Q_r(t) RegInt(λ(u_·), R_r)`. -/
def IsTranslatedConeData (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S))
    (μ : Measure E) [μ.IsAddHaarMeasure] (S : Finset ι) (d : ℕ) {ρ : Type} [Fintype ρ]
    (node : ρ → E) (Q : ρ → E → ℂ) (R : ρ → MvPolynomial ι ℂ) : Prop :=
  (∀ r, Q r ∈ polynomialFunctions E d) ∧
    ∀ p ∈ polynomialFunctions E d, ∀ (lam : E →ₗ[ℝ] ℂ) (t : E),
      (∀ i, 0 < (lam (coneEquiv hb S (bvec i))).re) →
      Integrable ({h | h - t ∈ region a w S 0}.indicator fun h => Complex.exp (lam h) * p h) μ ∧
      ∫ h, {h | h - t ∈ region a w S 0}.indicator (fun h => Complex.exp (lam h) * p h) h ∂μ =
        (changeConst μ (coneEquiv hb S) : ℂ) * Complex.exp (lam t) *
          ∑ r, p (node r) * (Q r t * negativeOrthantRegularizedIntegral
            (fun i => lam (coneEquiv hb S (bvec i))) (R r))

/-- **Existence of closed-form data.** The coefficients of a polynomial function of degree at most
`d` in a basis are combinations of its values at finitely many nodes; combined with
`exists_translatedCone_closedForm` for the basis elements this gives `IsTranslatedConeData`. -/
theorem exists_isTranslatedConeData [FiniteDimensional ℝ E]
    (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S))
    (μ : Measure E) [μ.IsAddHaarMeasure] (S : Finset ι) (d : ℕ) :
    ∃ (ρ : Type) (_ : Fintype ρ) (node : ρ → E) (Q : ρ → E → ℂ) (R : ρ → MvPolynomial ι ℂ),
      IsTranslatedConeData hb μ S d node Q R := by
  classical
  have hfd : FiniteDimensional ℂ (polynomialFunctions E d) :=
    Langlands.Global.finiteDimensional_polynomialFunctions d
  obtain ⟨d', B, m, nodes, coef, hB, hdec⟩ :=
    Langlands.Archimedean.InductionStages.exists_decomposition (polynomialFunctions E d)
  choose σ instσ Q R hQ H using fun i => exists_translatedCone_closedForm hb μ S (hB i)
  let : ∀ i, Fintype (σ i) := instσ
  refine ⟨Σ i : Fin d', (Fin (m i) × σ i), inferInstance, fun x => nodes x.1 x.2.1,
    fun x => coef x.1 x.2.1 • Q x.1 x.2.2, fun x => R x.1 x.2.2,
    fun x => Submodule.smul_mem _ _ (hQ _ _), fun p hp lam t hz => ?_⟩
  set c : Fin d' → ℂ := fun i => ∑ l, coef i l * p (nodes i l) with hc
  have hph : ∀ h, p h = ∑ i, c i * B i h := by
    intro h
    have h1 := congrFun (hdec p hp) h
    rw [Finset.sum_apply] at h1
    simpa only [Pi.smul_apply, smul_eq_mul] using h1
  have hind : ({h | h - t ∈ region a w S 0}.indicator fun h => Complex.exp (lam h) * p h) =
      fun h => ∑ i, c i * ({h | h - t ∈ region a w S 0}.indicator
        (fun h => Complex.exp (lam h) * B i h)) h := by
    funext h
    by_cases hm : h ∈ {h | h - t ∈ region a w S 0}
    · simp only [Set.indicator_of_mem hm]
      rw [hph h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp only [Set.indicator_of_notMem hm, mul_zero, Finset.sum_const_zero]
  rw [hind]
  refine ⟨integrable_finsetSum _ fun i _ => ((H i lam t hz).1).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun i _ => ((H i lam t hz).1).const_mul _, Fintype.sum_sigma,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, (H i lam t hz).2, Fintype.sum_prod_type]
  dsimp only
  have hrhs : ∀ l : Fin (m i), (∑ r : σ i, p (nodes i l) * ((coef i l • Q i r) t *
      negativeOrthantRegularizedIntegral (fun i => lam (coneEquiv hb S (bvec i))) (R i r))) =
      coef i l * p (nodes i l) * ∑ r : σ i, Q i r t *
        negativeOrthantRegularizedIntegral (fun i => lam (coneEquiv hb S (bvec i))) (R i r) := by
    intro l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun l _ => hrhs l, ← Finset.sum_mul]
  ring

omit [Fintype ι] [MeasurableSpace E] [BorelSpace E] in
/-- The cones `region a w S x` are open. -/
theorem isOpen_region [Finite ι] [FiniteDimensional ℝ E] (a w : ι → E →ₗ[ℝ] ℝ) (S : Finset ι)
    (x : ι → ℝ) : IsOpen (region a w S x) := by
  have h : region a w S x = ⋂ i, {h | vertexCoord S x i < mixed a w S h i} := by
    ext h
    simp only [region, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    ((LinearMap.proj i ∘ₗ mixed a w S).continuous_of_finiteDimensional)

omit [Fintype ι] [MeasurableSpace E] [BorelSpace E] in
/-- The cones `region a w S x` are nonempty. -/
theorem region_nonempty (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S)) (S : Finset ι)
    (x : ι → ℝ) : (region a w S x).Nonempty :=
  ⟨conePoint hb S x + coneEquiv hb S (fun _ => -1),
    (conePoint_add_coneEquiv_mem_region_iff hb S x _).mpr (by simp)⟩

omit [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- The closed form `t ↦ c · e^{λ(t)} ∑_r Q_r(t) N_r`, with polynomial functions `Q_r` of degree
at most `d`, is a polynomial exponential function with the single exponent `λ` and at most
`d + 1` terms in Lapid's count. -/
theorem isPolyExpWithin_closedForm {V : Type*} [AddCommGroup V] [Module ℝ V] {σ : Type*}
    [Fintype σ] {d : ℕ} (Q : σ → V → ℂ) (hQ : ∀ r, Q r ∈ polynomialFunctions V d)
    (lam : V →ₗ[ℝ] ℂ) (c : ℂ) (N : σ → ℂ) :
    IsPolyExpWithin {lam} (d + 1) (fun t => c * Complex.exp (lam t) * ∑ r, Q r t * N r) := by
  refine ⟨1, fun _ => lam, fun _ => d, fun _ t => c * ∑ r, Q r t * N r, fun _ => rfl, fun _ => ?_,
    by simp, fun v => ?_⟩
  · have he : (fun t => c * ∑ r, Q r t * N r) = c • ∑ r, N r • Q r := by
      funext t
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [he]
    exact Submodule.smul_mem _ c (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hQ r))
  · simp only [Fin.sum_univ_one]
    ring

end Langlands.Analysis.ConeIntegral

namespace Langlands.Analysis

open Langlands.Global (polynomialFunctions)

/-- **Multiplication by an exponential polynomial with one exponent.** If `g ∈ PE_{≤ l}(A)` and
`Q` is a polynomial function of degree at most `d`, then `v ↦ e^{μ(v)} Q(v) g(v)` lies in
`PE_{≤ l (d + 1)}(μ + A)`. -/
theorem IsPolyExpWithin.exp_mul_polynomial_mul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Set (V →ₗ[ℝ] ℂ)} {l d : ℕ} {g : V → ℂ} (hg : IsPolyExpWithin A l g)
    (lam0 : V →ₗ[ℝ] ℂ) {Q : V → ℂ} (hQ : Q ∈ polynomialFunctions V d) :
    IsPolyExpWithin ((fun κ => lam0 + κ) '' A) (l * (d + 1))
      (fun v => Complex.exp (lam0 v) * Q v * g v) := by
  obtain ⟨m, lam, dd, P, hlam, hP, hd, hgv⟩ := hg
  refine ⟨m, fun k => lam0 + lam k, fun k => d + dd k, fun k => Q * P k,
    fun k => ⟨lam k, hlam k, rfl⟩, fun k => PolyExpLimit.mul_mem_pol hQ (hP k), ?_, fun v => ?_⟩
  · calc ∑ k, (d + dd k + 1) ≤ ∑ k, (dd k + 1) * (d + 1) :=
        Finset.sum_le_sum fun k _ => by nlinarith [Nat.zero_le d, Nat.zero_le (dd k)]
      _ = (∑ k, (dd k + 1)) * (d + 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ l * (d + 1) := Nat.mul_le_mul_right _ hd
  · change Complex.exp (lam0 v) * Q v * g v = _
    rw [hgv v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.mul_apply, LinearMap.add_apply, Complex.exp_add]
    ring

end Langlands.Analysis
