import Langlands.Stabilization.Local.WeightedReal.RealPolynomialSublevel
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Polynomial sublevel volumes by counting dilations -/

noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

private def node (N i : ℕ) : ℝ := ((N : ℝ) + i) / (2 * N)

private theorem node_bounds {N i : ℕ} (hi : i ∈ Finset.range N) :
    node N i ∈ Icc (1/2 : ℝ) 1 := by
  have hi' := Finset.mem_range.mp hi
  have h : (i : ℝ) < N := by exact_mod_cast hi'
  have hN : (0 : ℝ) < N := (Nat.cast_nonneg i).trans_lt h
  unfold node
  rw [mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

private theorem node_separated {N i j : ℕ} (hN : 0 < N) (h : i ≠ j) :
    1 ≤ (2 * N : ℝ) * |node N i - node N j| := by
  have hn : (0 : ℝ) < 2 * N := by positivity
  rw [← abs_of_pos hn, ← abs_mul]
  have he : (2 * N : ℝ) * (node N i - node N j) = (i : ℝ) - j := by
    unfold node
    field_simp
    ring
  rw [he, le_abs]
  rcases lt_or_gt_of_ne h with h' | h'
  · right
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j from h')
    linarith
  · left
    have : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i from h')
    linarith

private theorem node_basis_bound {d N : ℕ} (hN : 0 < N) {s : Finset ℕ}
    (hs : s ⊆ Finset.range N) (hcard : s.card = d + 1) {i : ℕ} (hi : i ∈ s) :
    ‖(Lagrange.basis s (node N) i).eval 0‖ ≤ (2 * N : ℝ) ^ d := by
  rw [Lagrange.basis, eval_prod, norm_prod]
  calc
    _ ≤ ∏ _j ∈ s.erase i, (2 * N : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro j hj
      have hji := (Finset.ne_of_mem_erase hj).symm
      have h := node_separated hN hji
      have hpos : 0 < |node N i - node N j| := by
        by_contra! hle
        linarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2*N by positivity) hle]
      have hb := node_bounds (hs (Finset.mem_of_mem_erase hj))
      rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, zero_sub,
        norm_mul, norm_inv, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, inv_mul_le_iff₀ hpos]
      rw [abs_of_nonneg (by linarith [hb.1] : 0 ≤ node N j), mul_comm]
      exact hb.2.trans h
    _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem hi, hcard, Nat.add_sub_cancel]

private theorem few_small_nodes {d N : ℕ} (hN : 0 < N) (q : ℝ[X]) (hq : q.natDegree ≤ d)
    {s : Finset ℕ} (hs : s ⊆ Finset.range N)
    (hsmall : ∀ i ∈ s, ((d : ℝ) + 1) * (2 * N : ℝ) ^ d * ‖q.eval (node N i)‖ < ‖q.eval 0‖) :
    s.card ≤ d := by
  by_contra! hlt
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hlt
  have hinj : Set.InjOn (node N) t := by
    intro i _ j _ hij
    by_contra hne
    exact one_pos.not_ge (by simpa [hij] using node_separated hN hne : (1 : ℝ) ≤ 0)
  have hdeg : q.degree < t.card := by
    refine degree_le_natDegree.trans_lt ?_
    rw [ht]
    exact_mod_cast Nat.lt_succ_of_le hq
  have he := congrArg (eval (0 : ℝ)) (Lagrange.eq_interpolate hinj hdeg)
  rw [Lagrange.interpolate_apply, eval_finsetSum] at he
  have hd : (0 : ℝ) < d + 1 := by positivity
  have htne : t.Nonempty := Finset.card_pos.mp (by rw [ht]; omega)
  apply lt_irrefl ‖q.eval 0‖
  calc
    ‖q.eval 0‖ = _ := congrArg norm he
    _ ≤ _ := norm_sum_le _ _
    _ < ∑ _i ∈ t, ‖q.eval 0‖ / ((d : ℝ) + 1) := by
      refine Finset.sum_lt_sum_of_nonempty htne fun i hi => ?_
      rw [eval_mul, eval_C, norm_mul, lt_div_iff₀ hd]
      have hb := node_basis_bound hN (hts.trans hs) ht hi
      apply lt_of_le_of_lt _ (hsmall i (hts hi))
      calc
        _ ≤ ‖q.eval (node N i)‖ * (2 * N : ℝ) ^ d * ((d : ℝ) + 1) := by gcongr
        _ = _ := by ring
    _ = ‖q.eval 0‖ := by
      rw [Finset.sum_const, nsmul_eq_mul, ht, Nat.cast_succ]
      exact mul_div_cancel₀ _ hd.ne'

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem few_small_values {d N : ℕ} (hN : 0 < N) {p : E → F}
    (hp : PolynomialOnLines d p) (x y : E) {s : Finset ℕ} (hs : s ⊆ Finset.range N)
    (hsmall : ∀ i ∈ s, ((d : ℝ) + 1) * (2 * N : ℝ) ^ d * ‖p (x + node N i • y)‖ < ‖p x‖) :
    s.card ≤ d := by
  obtain ⟨φ, hφ, hx⟩ := exists_dual_vector'' ℝ (p x)
  change φ (p x) = ‖p x‖ at hx
  obtain ⟨q, hq, he⟩ := hp.2 x y φ
  refine few_small_nodes hN q hq hs fun i hi => ?_
  rw [he, he, zero_smul, add_zero, hx, Real.norm_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hsmall i hi)
  exact (φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private theorem sum_mass_of_overlap (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {L : Set E} (hL : IsCompact L) (A : ℕ → Set E) (N d : ℕ)
    (hm : ∀ i, MeasurableSet (A i)) (hs : ∀ i ∈ Finset.range N, A i ⊆ L)
    (hcount : ∀ y : E, ∀ s ⊆ Finset.range N, (∀ i ∈ s, y ∈ A i) → s.card ≤ d) :
    ∑ i ∈ Finset.range N, μ.real (A i) ≤ (d : ℝ) * μ.real L := by
  classical
  have hfin := hL.measure_lt_top (μ := μ)
  let f (i : ℕ) := (A i).indicator (1 : E → ℝ)
  have hf (i : ℕ) (hi : i ∈ Finset.range N) : Integrable (f i) μ :=
    (integrable_indicator_iff (hm i)).mpr
      (integrableOn_const (measure_mono (hs i hi) |>.trans_lt hfin).ne)
  have hg : Integrable (L.indicator fun _ => (d : ℝ)) μ :=
    (integrable_indicator_iff hL.measurableSet).mpr (integrableOn_const hfin.ne)
  calc
    _ = ∫ y, ∑ i ∈ Finset.range N, f i y ∂μ := by
      rw [integral_finsetSum _ hf]
      exact Finset.sum_congr rfl fun i _ => (integral_indicator_one (hm i)).symm
    _ ≤ ∫ y, L.indicator (fun _ => (d : ℝ)) y ∂μ := by
      apply integral_mono (integrable_finsetSum _ hf) hg
      intro y
      by_cases hy : y ∈ L
      · rw [indicator_of_mem hy]
        have h := hcount y ((Finset.range N).filter (fun i => y ∈ A i)) (Finset.filter_subset _ _)
          (fun i hi => (Finset.mem_filter.mp hi).2)
        simp only [f, indicator, Pi.one_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        exact_mod_cast h
      · rw [indicator_of_notMem hy]
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro i hi
        exact indicator_of_notMem (fun h => hy (hs i hi h)) _
    _ = _ := by rw [integral_indicator_const _ hL.measurableSet, smul_eq_mul, mul_comm]

private theorem mass_le_mass_dilate (μ : Measure E) [μ.IsAddHaarMeasure]
    (x : E) (A : Set E) {t : ℝ} (ht : t ∈ Icc (1/2 : ℝ) 1) :
    μ A ≤ μ ((fun y : E => x + t • y) ⁻¹' A) := by
  have ht' : 0 < t := by linarith [ht.1]
  change μ A ≤ μ ((t • ·) ⁻¹' ((x + ·) ⁻¹' A))
  rw [μ.addHaar_preimage_smul ht'.ne', measure_preimage_add]
  apply le_mul_of_one_le_left zero_le
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_of_pos (by positivity)]
  exact one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ ht'.le ht.2)

set_option maxHeartbeats 600000 in
/-- Interpolate at zero along each line and integrate the count of small values. -/
theorem realPolynomialSublevel (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E) [μ.IsAddHaarMeasure] :
    RealPolynomialSublevelStatement E F μ := by
  intro K S hK hS d
  let L := (fun u : ℝ × E × E => u.1 • (u.2.1 - u.2.2)) '' (Icc 1 2 ×ˢ (K ×ˢ S))
  have hL : IsCompact L := (isCompact_Icc.prod (hK.prod hS)).image
    (continuous_fst.smul (continuous_snd.fst.sub continuous_snd.snd))
  refine ⟨(d : ℝ) * μ.real L, mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg, ?_⟩
  intro p hp x hx N hN
  let B := {z ∈ K | ((d : ℝ) + 1) * (2 * N : ℝ) ^ d * ‖p z‖ < ‖p x‖}
  let A (i : ℕ) := (fun y => x + node N i • y) ⁻¹' B
  have hB : MeasurableSet B := hK.measurableSet.inter
    (isOpen_lt (continuous_const.mul hp.1.norm) continuous_const).measurableSet
  have hm (i : ℕ) : MeasurableSet (A i) :=
    hB.preimage (continuous_const.add (continuous_const.smul continuous_id)).measurable
  have hs (i : ℕ) (hi : i ∈ Finset.range N) : A i ⊆ L := by
    intro y hy
    have ht := node_bounds hi
    have ht' : 0 < node N i := by linarith [ht.1]
    refine ⟨((node N i)⁻¹, x + node N i • y, x), ⟨⟨?_, ?_⟩, hy.1, hx⟩, ?_⟩
    · exact (one_le_inv₀ ht').mpr ht.2
    · rw [inv_le_iff_one_le_mul₀ ht']
      linarith [ht.1]
    · simp only [add_sub_cancel_left, inv_smul_smul₀ ht'.ne']
  calc
    _ = ∑ _i ∈ Finset.range N, μ.real B := by simp [B]
    _ ≤ ∑ i ∈ Finset.range N, μ.real (A i) := by
      refine Finset.sum_le_sum fun i hi => ENNReal.toReal_mono ?_
        (mass_le_mass_dilate μ x B (node_bounds hi))
      exact ((measure_mono (hs i hi)).trans_lt hL.measure_lt_top).ne
    _ ≤ _ := sum_mass_of_overlap μ hL A N d hm hs fun y s hsub hy =>
      few_small_values hN hp x y hsub fun i hi => (hy i hi).2

end Langlands.Stabilization.Local.WeightedReal
