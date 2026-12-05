import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots

/-! # Polynomial growth off a hypersurface forces a polynomial -/

open scoped BigOperators Nat
open Filter Topology Metric

namespace Langlands.Analysis.SeveralComplex

/-- Removable singularities at finitely many points, keeping a continuous bound. -/
theorem exists_differentiable_extension_of_finset {S : Finset ℂ} {g : ℂ → ℂ} {B : ℂ → ℝ}
    (hB : Continuous B) (hd : ∀ t ∉ S, DifferentiableAt ℂ g t) (hb : ∀ t ∉ S, ‖g t‖ ≤ B t) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ t ∉ S, G t = g t) ∧ ∀ t, ‖G t‖ ≤ B t := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty =>
    exact ⟨g, fun t => hd t (Finset.notMem_empty t), fun t _ => rfl,
      fun t => hb t (Finset.notMem_empty t)⟩
  | insert a S ha ih =>
    have hopen : IsOpen ((S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
    obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.mp hopen a (by simpa using ha)
    have hball (t : ℂ) (ht : t ∈ ball a ε) (hta : t ≠ a) : t ∉ insert a S := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hta, by simpa using hεS ht⟩
    obtain ⟨M, hM⟩ := (isCompact_closedBall a ε).exists_bound_of_continuousOn
      hB.continuousOn
    set g' : ℂ → ℂ := Function.update g a (limUnder (𝓝[≠] a) g) with hg'
    have hdball : DifferentiableOn ℂ g' (ball a ε) := by
      apply Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds a hε)
      · intro t ht
        exact (hd t (hball t ht.1 ht.2)).differentiableWithinAt
      · refine ⟨M, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        exact (hb t (hball t ht.1 ht.2)).trans
          ((le_abs_self _).trans (by simpa using hM t (ball_subset_closedBall ht.1)))
    have hg'a : DifferentiableAt ℂ g' a := hdball.differentiableAt (ball_mem_nhds a hε)
    have hd' : ∀ t ∉ S, DifferentiableAt ℂ g' t := by
      intro t ht
      by_cases hta : t = a
      · exact hta ▸ hg'a
      · have heq : g' =ᶠ[𝓝 t] g := by
          filter_upwards [isOpen_ne.mem_nhds hta] with u hu
          exact Function.update_of_ne hu _ _
        exact (hd t (by simp [hta, ht])).congr_of_eventuallyEq heq
    have hb' : ∀ t ∉ S, ‖g' t‖ ≤ B t := by
      intro t ht
      by_cases hta : t = a
      · subst hta
        have h1 : Tendsto g' (𝓝[≠] t) (𝓝 (g' t)) :=
          hg'a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto B (𝓝[≠] t) (𝓝 (B t)) :=
          hB.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto_of_tendsto h1.norm h2 ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds t hε)]
          with u hu hub
        have hut : u ≠ t := hu
        rw [hg', Function.update_of_ne hut]
        exact hb u (hball u hub hut)
      · rw [hg', Function.update_of_ne hta]
        exact hb t (by simp [hta, ht])
    obtain ⟨G, hG, hGg, hGB⟩ := ih hd' hb'
    refine ⟨G, hG, fun t ht => ?_, hGB⟩
    have hta : t ≠ a := fun h => ht (by simp [h])
    have htS : t ∉ S := fun h => ht (by simp [h])
    rw [hGg t htS, hg', Function.update_of_ne hta]

private theorem iteratedDeriv_zero_of_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {d n : ℕ} (hd : d < n) {C : ℝ}
    (hC : ∀ z, 1 ≤ ‖z‖ → ‖f z‖ ≤ C * ‖z‖ ^ d) :
    iteratedDeriv n f 0 = 0 := by
  by_contra hne
  have hn : 0 < ‖iteratedDeriv n f 0‖ := norm_pos_iff.mpr hne
  let M : ℝ := n.factorial * C
  let R : ℝ := max 1 ((M + 1) / ‖iteratedDeriv n f 0‖)
  have hR : 1 ≤ R := le_max_left _ _
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR₀
    (c := 0) (C := C * R ^ d) hf.diffContOnCl (by
      intro z hz
      have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      simpa only [hzR] using hC z (hzR.symm ▸ hR))
  have hscaled := (le_div_iff₀ (pow_pos hR₀ n)).mp hbound
  have hpow : R ^ d * R ≤ R ^ n := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hR hd
  have hle : ‖iteratedDeriv n f 0‖ * (R ^ d * R) ≤ M * R ^ d :=
    (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans (by
      simpa only [M, mul_assoc] using hscaled)
  have hle' : ‖iteratedDeriv n f 0‖ * R ≤ M := by
    apply (mul_le_mul_iff_right₀ (pow_pos hR₀ d)).mp
    convert hle using 1 <;> ring
  have hgt := (div_le_iff₀ hn).mp
    (le_max_right 1 ((M + 1) / ‖iteratedDeriv n f 0‖))
  change M + 1 ≤ R * ‖iteratedDeriv n f 0‖ at hgt
  rw [mul_comm] at hgt
  linarith

/-- An entire function bounded by `C (1 + |t|)^D` is its Taylor polynomial of degree `D`. -/
theorem eq_sum_range_of_differentiable_of_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C : ℝ} {D : ℕ} (hC : ∀ t, ‖f t‖ ≤ C * (1 + ‖t‖) ^ D) (t : ℂ) :
    f t = ∑ n ∈ Finset.range (D + 1), (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * t ^ n := by
  have hC' : ∀ z, 1 ≤ ‖z‖ → ‖f z‖ ≤ (C * 2 ^ D) * ‖z‖ ^ D := by
    intro z hz
    have hC0 : 0 ≤ C := by
      have h := (norm_nonneg (f 0)).trans (hC 0)
      have hp : (0 : ℝ) < (1 + ‖(0 : ℂ)‖) ^ D := by positivity
      exact nonneg_of_mul_nonneg_left h hp
    calc ‖f z‖ ≤ C * (1 + ‖z‖) ^ D := hC z
      _ ≤ C * (2 * ‖z‖) ^ D := by
          gcongr
          linarith
      _ = (C * 2 ^ D) * ‖z‖ ^ D := by rw [mul_pow]; ring
  have ht := Complex.taylorSeries_eq_of_entire' 0 t hf
  simp only [sub_zero] at ht
  rw [tsum_eq_sum (s := Finset.range (D + 1))] at ht
  · exact ht.symm
  · intro n hn
    rw [iteratedDeriv_zero_of_growth hf (by simpa using hn) hC', mul_zero, zero_mul]

/-- Evaluating a multivariate polynomial along a parametrized affine line. -/
theorem polynomial_eval_aeval_line {ι : Type*} (δ : MvPolynomial ι ℂ) (c v : ι → ℂ) (t : ℂ) :
    Polynomial.eval t (MvPolynomial.aeval
        (fun i => Polynomial.C (c i) + Polynomial.C (v i) * Polynomial.X) δ) =
      MvPolynomial.eval (fun i => c i + v i * t) δ := by
  induction δ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private noncomputable def shiftedDiagonalPolynomial {ι : Type*} [Fintype ι] {n : ℕ}
    (c₀ : ι → ℂ) (L : ContinuousMultilinearMap ℂ (fun _ : Fin n => ι → ℂ) ℂ) :
    MvPolynomial ι ℂ := by
  classical
  exact ∑ a : Fin n → ι, MvPolynomial.C (L fun j => Pi.single (a j) 1) *
    ∏ j, (MvPolynomial.X (a j) - MvPolynomial.C (c₀ (a j)))

private theorem eval_shiftedDiagonalPolynomial {ι : Type*} [Fintype ι] {n : ℕ}
    (c₀ : ι → ℂ) (L : ContinuousMultilinearMap ℂ (fun _ : Fin n => ι → ℂ) ℂ) (c : ι → ℂ) :
    MvPolynomial.eval c (shiftedDiagonalPolynomial c₀ L) = L fun _ => c - c₀ := by
  classical
  set x := c - c₀ with hxdef
  have hx : (fun _ : Fin n => x) = fun _ => ∑ i, Pi.single i (x i) := by
    simp only [Finset.univ_sum_single]
  rw [hx]
  change _ = L.toMultilinearMap (fun _ => ∑ i, Pi.single i (x i))
  rw [MultilinearMap.map_sum]
  simp only [shiftedDiagonalPolynomial, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
    map_sub, MvPolynomial.eval_X]
  apply Finset.sum_congr rfl
  intro a _
  have hsingle (j : Fin n) : Pi.single (a j) (x (a j)) = x (a j) • Pi.single (a j) 1 := by
    ext i
    by_cases hij : i = a j <;> simp [hij]
  simp only [hsingle, MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
  simp only [hxdef, Pi.sub_apply]
  rfl

/-- A function on complex affine space that is analytic off the zero set of a nonzero
polynomial `δ` and has polynomial growth there agrees there with a polynomial. -/
theorem exists_mvPolynomial_eq_of_analyticAt_of_growth {ι : Type*} [Fintype ι]
    {δ : MvPolynomial ι ℂ} (hδ : δ ≠ 0) {f : (ι → ℂ) → ℂ}
    (hf : ∀ c, MvPolynomial.eval c δ ≠ 0 → AnalyticAt ℂ f c)
    {C : ℝ} {D : ℕ} (hC : ∀ c, MvPolynomial.eval c δ ≠ 0 → ‖f c‖ ≤ C * (1 + ‖c‖) ^ D) :
    ∃ p : MvPolynomial ι ℂ, ∀ c, MvPolynomial.eval c δ ≠ 0 → MvPolynomial.eval c p = f c := by
  classical
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ι → ℂ, MvPolynomial.eval c₀ δ ≠ 0 := by
    by_contra h
    push Not at h
    exact hδ (MvPolynomial.funext fun x => by simpa using h x)
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg (f c₀)).trans (hC c₀ hc₀)
    have hp : (0 : ℝ) < (1 + ‖c₀‖) ^ D := by positivity
    exact nonneg_of_mul_nonneg_left h hp
  obtain ⟨p, hp⟩ := hf c₀ hc₀
  have hp₀ : HasFPowerSeriesAt (fun z => f (z + c₀)) p 0 := by
    have h := hp.comp_sub (-c₀)
    simpa [sub_neg_eq_add] using h
  refine ⟨∑ n ∈ Finset.range (D + 1), shiftedDiagonalPolynomial c₀ (p n), fun c hc => ?_⟩
  set v := c - c₀ with hv
  -- the line through `c₀` and `c`
  let ℓ : ℂ → ι → ℂ := fun t => t • v + c₀
  let g : ℂ → ℂ := fun t => f (ℓ t)
  -- the polynomial cutting out the bad points of the line
  let q : Polynomial ℂ := MvPolynomial.aeval
    (fun i => Polynomial.C (c₀ i) + Polynomial.C (v i) * Polynomial.X) δ
  have hq (t : ℂ) : Polynomial.eval t q = MvPolynomial.eval (ℓ t) δ := by
    rw [polynomial_eval_aeval_line]
    have hline : (fun i => c₀ i + v i * t) = ℓ t := by
      funext i
      simp [ℓ, add_comm, mul_comm]
    rw [hline]
  have hq0 : q ≠ 0 := by
    intro h
    have := hq 0
    rw [h] at this
    simp [ℓ] at this
    exact hc₀ this.symm
  set S := q.roots.toFinset
  have hgood (t : ℂ) (ht : t ∉ S) : MvPolynomial.eval (ℓ t) δ ≠ 0 := by
    rw [← hq]
    intro h
    exact ht (by simpa [S, Polynomial.mem_roots hq0] using h)
  have hℓ : Differentiable ℂ ℓ := (differentiable_id.smul_const v).add_const c₀
  have hd : ∀ t ∉ S, DifferentiableAt ℂ g t := fun t ht =>
    (hf _ (hgood t ht)).differentiableAt.comp t (hℓ t)
  let B : ℂ → ℝ := fun t => C * (1 + (‖t‖ * ‖v‖ + ‖c₀‖)) ^ D
  have hB : Continuous B := by fun_prop
  have hb : ∀ t ∉ S, ‖g t‖ ≤ B t := by
    intro t ht
    refine (hC _ (hgood t ht)).trans ?_
    show C * (1 + ‖ℓ t‖) ^ D ≤ C * (1 + (‖t‖ * ‖v‖ + ‖c₀‖)) ^ D
    gcongr
    calc ‖ℓ t‖ ≤ ‖t • v‖ + ‖c₀‖ := norm_add_le _ _
      _ = ‖t‖ * ‖v‖ + ‖c₀‖ := by rw [norm_smul]
  obtain ⟨G, hG, hGg, hGB⟩ := exists_differentiable_extension_of_finset hB hd hb
  have hGgrowth : ∀ t, ‖G t‖ ≤ (C * (1 + ‖v‖ + ‖c₀‖) ^ D) * (1 + ‖t‖) ^ D := by
    intro t
    refine (hGB t).trans ?_
    rw [mul_assoc, ← mul_pow]
    show C * (1 + (‖t‖ * ‖v‖ + ‖c₀‖)) ^ D ≤ _
    gcongr
    nlinarith [norm_nonneg t, norm_nonneg v, norm_nonneg c₀]
  have hnotS (t : ℂ) (ht : MvPolynomial.eval (ℓ t) δ ≠ 0) : t ∉ S := by
    intro h
    have h' := (Polynomial.mem_roots hq0).mp (Multiset.mem_toFinset.mp h)
    rw [Polynomial.IsRoot, hq] at h'
    exact ht h'
  have h0S : (0 : ℂ) ∉ S := hnotS 0 (by simpa [ℓ] using hc₀)
  have hℓ1 : ℓ 1 = c := by simp [ℓ, hv]
  have h1S : (1 : ℂ) ∉ S := hnotS 1 (by rw [hℓ1]; exact hc)
  have hGeq : G =ᶠ[𝓝 0] g := by
    filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds h0S] with t ht
    exact hGg t ht
  let l := ContinuousLinearMap.toSpanSingleton ℂ v
  have hgl : g = (fun z => f (z + c₀)) ∘ l := by
    funext t
    simp [g, ℓ, l, ContinuousLinearMap.toSpanSingleton_apply]
  have hseries : HasFPowerSeriesAt g (p.compContinuousLinearMap l) 0 := by
    rw [hgl]
    exact HasFPowerSeriesAt.compContinuousLinearMap (u := l) (by simpa [l] using hp₀)
  obtain ⟨r, hr⟩ := hseries
  have hcoeff (n : ℕ) : p n (fun _ => v) = (n ! : ℂ)⁻¹ * iteratedDeriv n g 0 := by
    have hn := hr.factorial_smul (y := (1 : ℂ)) n
    rw [iteratedDeriv_eq_iteratedFDeriv]
    simp only [FormalMultilinearSeries.compContinuousLinearMap,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, l,
      ContinuousLinearMap.toSpanSingleton_apply_one, nsmul_eq_mul] at hn
    rw [← hn, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul]
  have htaylor := eq_sum_range_of_differentiable_of_growth hG hGgrowth 1
  calc MvPolynomial.eval c (∑ n ∈ Finset.range (D + 1), shiftedDiagonalPolynomial c₀ (p n))
      = ∑ n ∈ Finset.range (D + 1), p n (fun _ => v) := by
        simp only [map_sum, eval_shiftedDiagonalPolynomial, hv]
    _ = ∑ n ∈ Finset.range (D + 1), (n ! : ℂ)⁻¹ * iteratedDeriv n G 0 * 1 ^ n := by
        apply Finset.sum_congr rfl
        intro n _
        rw [hcoeff, hGeq.iteratedDeriv_eq, one_pow, mul_one]
    _ = G 1 := htaylor.symm
    _ = g 1 := hGg 1 h1S
    _ = f c := by simp only [g, hℓ1]

end Langlands.Analysis.SeveralComplex
