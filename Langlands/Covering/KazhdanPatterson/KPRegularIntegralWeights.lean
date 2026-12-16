import Langlands.Covering.KazhdanPatterson.KPFixedCentreRegularRay

/-! # Clearing the linear coefficient of a regular comparison

We adapt the exterior mass argument of `KPFixedCentreMomentFiniteness` to
an arbitrary complex coefficient on the source side. Only the spectral
weights need to be nonnegative integers.
-/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter Topology Finset HarishChandraSchwartz BaseChange Multiplicative Unramified
open scoped Classical

namespace SpectralMoments

variable {I : Type*} {n : ℕ} {x : I → Fin n → ℂ} {c : I → ℕ} {u : Fin n → ℂ} {b : ℂ}

private def Moments (x : I → Fin n → ℂ) (c : I → ℕ) (u : Fin n → ℂ) (b : ℂ) : Prop :=
  ∀ k : ℕ, 0 < k → HasSum (fun i => (c i : ℂ) * ∑ j, x i j ^ k) (b * ∑ j, u j ^ k)

private theorem summable_norm (h : Moments x c u b) (hn : 0 < n) :
    Summable (fun i => (c i : ℝ) * (min ‖x i‖ 1) ^ n) := by
  obtain ⟨ε, hε, hb⟩ := Analysis.uniformPowerSumLowerBound n hn
  let P (k : ℕ) (i : I) := ‖(c i : ℂ) * ∑ j, x i j ^ k‖
  have hP : Summable (fun i => ∑ k ∈ Icc 1 n, P k i) :=
    summable_sum fun k hk => (h k (mem_Icc.mp hk).1).summable.norm
  refine Summable.of_nonneg_of_le (fun i => by positivity) ?_ (hP.div_const ε)
  intro i
  rw [le_div_iff₀ hε]
  let d := min ‖x i‖ 1
  have hd : 0 ≤ d := by unfold d; positivity
  rcases hd.eq_or_lt with he | hp
  · change (c i : ℝ) * d ^ n * ε ≤ _
    rw [← he, zero_pow hn.ne', mul_zero, zero_mul]
    exact sum_nonneg fun _ _ => norm_nonneg _
  let t := (d : ℂ)⁻¹
  have ht : ‖t‖ = d⁻¹ := by simp [t, abs_of_nonneg hd]
  have hlarge : 1 ≤ ‖t • x i‖ := by
    rw [norm_smul, ht, le_inv_mul_iff₀ hp, mul_one]
    exact min_le_left _ _
  obtain ⟨k, hk, hk'⟩ := hb _ hlarge
  refine le_trans ?_ (single_le_sum (f := fun k => P k i) (fun _ _ => norm_nonneg _) hk)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, norm_mul, norm_pow, ht, inv_pow] at hk'
  have hk'' := (le_inv_mul_iff₀ (pow_pos hp k)).mp hk'
  change (c i : ℝ) * d ^ n * ε ≤ ‖(c i : ℂ) * ∑ j, x i j ^ k‖
  rw [norm_mul, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hd (min_le_right _ _) (mem_Icc.mp hk).2) hε.le).trans hk'')
    (Nat.cast_nonneg _)

/-- Only finitely many contributing rows meet the exterior of the open unit
polydisc. After retaining those rows, the other power traces tend to zero in sum. -/
private theorem finite_approximation (h : Moments x c u b) (hn : 0 < n) :
    ∃ s : Finset I, (∀ i, c i ≠ 0 → 1 ≤ ‖x i‖ → i ∈ s) ∧
      Tendsto (fun k : ℕ => b * ∑ j, u j ^ k - ∑ i ∈ s, (c i : ℂ) * ∑ j, x i j ^ k)
        atTop (𝓝 0) := by
  have hs := summable_norm h hn
  have hsmall : ∀ᶠ i in cofinite, (c i : ℝ) * (min ‖x i‖ 1) ^ n < 1 :=
    hs.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨s, hs'⟩ := eventually_cofinite.mp hsmall |>.exists_finset_coe
  have hlt (i : I) (hi : i ∉ s) (hc : c i ≠ 0) : ‖x i‖ < 1 := by
    by_contra! hle
    have hmem : i ∉ {i | ¬ (c i : ℝ) * (min ‖x i‖ 1) ^ n < 1} := by rwa [← hs']
    apply hmem
    change ¬ (c i : ℝ) * (min ‖x i‖ 1) ^ n < 1
    rw [min_eq_right hle, one_pow, mul_one, not_lt]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
  refine ⟨s, fun i hc hle => Classical.byContradiction fun hi => (hlt i hi hc).not_ge hle, ?_⟩
  let J := (s : Set I)ᶜ
  let f (k : ℕ) (i : J) := (c i.val : ℂ) * ∑ j, x i.val j ^ k
  have hpt (i : J) : Tendsto (f · i) atTop (𝓝 0) := by
    by_cases hc : c i.val = 0
    · simp [f, hc]
    have ht (j : Fin n) : Tendsto (fun k : ℕ => x i.val j ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        ((norm_le_pi_norm (x i.val) j).trans_lt (hlt i.val i.property hc))
    simpa [f] using (tendsto_finsetSum univ (fun j _ => ht j)).const_mul (c i.val : ℂ)
  have hb : ∀ᶠ k in atTop, ∀ i : J,
      ‖f k i‖ ≤ (n : ℝ) * ((c i.val : ℝ) * (min ‖x i.val‖ 1) ^ n) := by
    filter_upwards [eventually_ge_atTop n] with k hk i
    by_cases hc : c i.val = 0
    · simp [f, hc]
    have hlt' := hlt i.val i.property hc
    unfold f
    rw [norm_mul, Complex.norm_natCast, min_eq_left hlt'.le, mul_left_comm (n : ℝ)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg _)
    have hpoint (j : Fin n) : ‖x i.val j ^ k‖ ≤ ‖x i.val‖ ^ n := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ _) k).trans
        (pow_le_pow_of_le_one (norm_nonneg _) hlt'.le hk)
    simpa using sum_le_sum (s := univ) (fun j _ => hpoint j)
  have ht := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0)
    ((hs.subtype J).mul_left (n : ℝ)) hpt hb
  rw [tsum_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (s.hasSum_iff_compl.mp (h k hk)).tsum_eq

/-- In a finite exponential sum tending to zero, the coefficients on and
outside the unit circle have total zero, with repeated bases allowed. -/
private theorem large_mass_zero {J : Type*} [Fintype J] (v a : J → ℂ)
    (h : Tendsto (fun k : ℕ => ∑ j, a j * v j ^ k) atTop (𝓝 0)) :
    ∑ j, (if 1 ≤ ‖v j‖ then a j else 0) = 0 := by
  let S := univ.filter (fun j => 1 ≤ ‖v j‖)
  have hs : Tendsto (fun k : ℕ => ∑ j ∈ univ.filter (fun j => ¬ 1 ≤ ‖v j‖), a j * v j ^ k)
      atTop (𝓝 0) := by
    have ht (j) (hj : j ∈ univ.filter (fun j => ¬ 1 ≤ ‖v j‖)) :
        Tendsto (fun k : ℕ => a j * v j ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (lt_of_not_ge (mem_filter.mp hj).2)).const_mul (a j)
    simpa using tendsto_finsetSum _ ht
  have hS : Tendsto (fun k : ℕ => ∑ j : S, v j ^ k * (Polynomial.C (a j)).eval (k : ℂ))
      atTop (𝓝 0) := by
    have h' := h.sub hs
    rw [sub_zero] at h'
    refine h'.congr fun k => ?_
    simp only [Polynomial.eval_C, mul_comm (a _)]
    rw [sum_coe_sort S (fun j => v j ^ k * a j)]
    rw [sub_eq_iff_eq_add]
    exact (sum_filter_add_sum_filter_not univ (fun j => 1 ≤ ‖v j‖) (fun j => v j ^ k * a j)).symm
  have he := sum_pow_mul_eval_eq_zero_of_tendsto (ν := fun j : S => v j)
    (fun j => (mem_filter.mp j.property).2) (Q := fun j => Polynomial.C (a j)) hS 0
  simpa only [pow_zero, one_mul, Polynomial.eval_C, sum_coe_sort, S, sum_filter] using he

private theorem large_mass (h : Moments x c u b) (hn : 0 < n) :
    ∃ s : Finset I, (∀ i, c i ≠ 0 → 1 ≤ ‖x i‖ → i ∈ s) ∧
      ((∑ i ∈ s, c i * (univ.filter fun j => 1 ≤ ‖x i j‖).card : ℕ) : ℂ) =
        b * (univ.filter fun j => 1 ≤ ‖u j‖).card := by
  obtain ⟨s, hs, ht⟩ := finite_approximation h hn
  refine ⟨s, hs, ?_⟩
  let v : Fin n ⊕ (s × Fin n) → ℂ := Sum.elim u (fun p => x p.1 p.2)
  let a : Fin n ⊕ (s × Fin n) → ℂ := Sum.elim (fun _ => b) (fun p => -(c p.1 : ℂ))
  have hm := large_mass_zero v a (by
    refine ht.congr fun k => ?_
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [a, v, Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib, ← mul_sum,
      sub_eq_add_neg]
    rw [← sum_coe_sort s])
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hm
  have count (y : Fin n → ℂ) (d : ℂ) : (∑ j, if 1 ≤ ‖y j‖ then d else 0) =
      ((univ.filter fun j => 1 ≤ ‖y j‖).card : ℂ) * d := by
    rw [← sum_filter (fun j => 1 ≤ ‖y j‖) (fun _ => d), sum_const, nsmul_eq_mul]
  change (∑ j, if 1 ≤ ‖u j‖ then b else 0) +
    ∑ i : s, ∑ j, (if 1 ≤ ‖x i.val j‖ then -(c i.val : ℂ) else 0) = 0 at hm
  rw [count u] at hm
  simp_rw [fun i : s => count (x i.val) (-(c i.val : ℂ))] at hm
  simp only [mul_neg, sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at hm
  simp only [Nat.cast_sum, Nat.cast_mul, mul_comm b, mul_comm (c _ : ℂ)]
  rw [← sum_coe_sort s]
  exact hm.symm

private theorem clear_source (h : Moments x c u b) (hn : 0 < n) (hu : u ≠ 0) :
    ∃ d k : ℕ, d ≠ 0 ∧ (k : ℂ) = b * d := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have hj' : u j ≠ 0 := hj
  let z := (u j)⁻¹
  have h' : Moments (fun i k => x i k * z) c (fun k => u k * z) b := by
    intro k hk
    simpa only [mul_pow, ← sum_mul, mul_assoc] using (h k hk).mul_right (z ^ k)
  obtain ⟨s, _, he⟩ := large_mass h' hn
  exact ⟨_, _, (card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, by
    simp only [z, mul_inv_cancel₀ hj', norm_one, le_refl]⟩⟩).ne', he⟩

end SpectralMoments

namespace HasKPRegularWeightComparison

variable {I : Type*} {r : ℕ}
private theorem enumerate {n : ℕ} (s : Multiset ℂ) (hs : s.card = n) :
    ∃ x : Fin n → ℂ, Finset.univ.val.map x = s := by
  have h : s.toList.length = n := by simpa using hs
  rw [← h]
  exact ⟨s.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩

private theorem pad {n : ℕ} (s : Multiset ℂ) (hs : s.card ≤ n) (hz : 0 ∉ s) :
    ∃ x : Fin n → ℂ, (s ≠ 0 → x ≠ 0) ∧
      ∀ k : ℕ, 0 < k → ∑ j, x j ^ k = (s.map (fun z => z ^ k)).sum := by
  let t := s + Multiset.replicate (n - s.card) (0 : ℂ)
  obtain ⟨x, hx⟩ := enumerate (n := n) t (by simp [t, Nat.add_sub_of_le hs])
  refine ⟨x, ?_, ?_⟩
  · intro hn he
    obtain ⟨z, h⟩ := Multiset.exists_mem_of_ne_zero hn
    have h' : z ∈ t := Multiset.mem_add.mpr (Or.inl h)
    rw [← hx] at h'
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp h'
    rw [he, Pi.zero_apply] at h
    exact hz h
  · intro k hk
    change (Finset.univ.val.map ((fun z : ℂ => z ^ k) ∘ x)).sum = _
    rw [← Multiset.map_map, hx]
    simp [t, zero_pow hk.ne']

variable {l : Option I → ℕ} {m : Option I → Multiset (Fin (r + 1) → ℂˣ)}
  {a : Option I → ℂ}

/-- Integrality on the spectral side forces a common denominator when the
source has at least one exponent. -/
theorem clear_spectral_weights (h : HasKPRegularWeightComparison l m a)
    (ha : ∀ i, ∃ k : ℕ, a (some i) = k) (hne : m none ≠ 0)
    {n : ℕ} (hn : 0 < n) (hm : ∀ i, (m i).card ≤ n) :
    ∃ (d : ℕ) (t : Option I → ℕ), d ≠ 0 ∧ (∀ i, (t i : ℂ) = a i * d) ∧
      HasKPRegularWeightComparison l m (fun i => (t i : ℂ)) := by
  choose c hc using ha
  let d : Fin (r + 1) → ℤ := fun i => (r : ℤ) - i.val
  have hd : StrictAnti d := fun _ _ hij => sub_lt_sub_left (Int.ofNat_lt.mpr hij) _
  let s := fun i => (m i).map (fun x => tupleWeightCharacter x (ofAdd (l i • d)))
  have hs (i) : (s i).card ≤ n := by simpa only [s, Multiset.card_map] using hm i
  have hz (i) : 0 ∉ s i := by
    intro hzero
    obtain ⟨z, _, hval⟩ := Multiset.mem_map.mp hzero
    let χ := tupleWeightCharacter z
    let g := ofAdd (l i • d)
    have he : χ g = 0 := hval
    have := χ.map_mul g g⁻¹
    simp [he] at this
  choose x hx hp using fun i => pad (s i) (hs i) (hz i)
  have htr : SpectralMoments.Moments (fun i => x (some i)) c
      (x none) (a none) := by
    intro k hk
    let w : StrictWeight (r + 1) := ⟨k • d, fun i j hij => by
      simp only [Pi.smul_apply, nsmul_eq_mul]
      exact mul_lt_mul_of_pos_left (hd hij) (by exact_mod_cast hk)⟩
    have hw : w.val (Fin.last r) = 0 := by simp [w, d]
    have eq (i : Option I) : ∑ j, x i j ^ k =
        ((m i).map (fun z => tupleWeightCharacter z (ofAdd (l i • w.val)))).sum := by
      rw [hp i k hk, show l i • w.val = k • (l i • d) from smul_comm _ _ _, ofAdd_nsmul]
      simp only [s, Multiset.map_map, Function.comp_def, map_pow]
    simp only [eq]
    simpa only [hc] using h w hw
  obtain ⟨N, k, hN, hk⟩ := SpectralMoments.clear_source htr hn
    (hx none (by simpa [s] using hne))
  let t : Option I → ℕ := fun i => i.elim k (fun j => c j * N)
  have ht : ∀ i, (t i : ℂ) = a i * N := by
    rintro (_ | i)
    · exact hk
    · simp only [t, Option.elim_some, Nat.cast_mul, hc]
  refine ⟨N, t, hN, ht, ?_⟩
  intro w hw tr
  simp only [ht, mul_right_comm _ (N : ℂ)]
  exact (h w hw).mul_right _

end HasKPRegularWeightComparison

/-- Spherical isolation with only the spectral coefficients of the dominating
comparison integral. Its source coefficient may be any complex number. -/
def KPRegularIntegralWeightsStatement : Prop :=
  ∀ {I : Type} {r : ℕ} {l : Option I → ℕ} {m : Option I → Multiset (Fin (r+1) → ℂˣ)}
    {a : Option I → ℂ}, HasKPRegularWeightComparison l m a →
    (∀ i, ∃ k : ℕ, a (some i) = k) → (∀ i, l i ≠ 0) →
    ∀ (b : Option I → Fin (r+1) → ℂˣ) (spherical : Option I → Prop),
      spherical none → HasWeylJacquetSupport b spherical m →
    ∀ q : Option I → ℂ, HasKPRegularWeightComparison l m q →
      (∀ i, q (some i) ≠ 0 → a (some i) ≠ 0) →
    ∀ z : ℂˣ, (∀ i, q i ≠ 0 → m i ≠ 0 → ∏ j, (b i ^ l i) j = z) →
    let label := fun i => Eigenvalues.power (Eigenvalues.ofTuple (b i)) (l i)
    HasSum (fun i => if spherical (some i) ∧ label (some i) = label none then q (some i) else 0)
      (q none)

theorem kpRegularIntegralWeights : KPRegularIntegralWeightsStatement := by
  intro I r l m a h ha hl b spherical hsp hs q hq hdom z hz label
  have hcard (i) : (m i).card ≤ Fintype.card (Equiv.Perm (Fin (r+1))) := by
    simpa [weylTupleMultiset] using Multiset.card_le_card (hs i).1
  have hne : m none ≠ 0 := by
    rw [(hs none).2.1 hsp]
    simp [weylTupleMultiset, Finset.univ_nonempty.ne_empty]
  obtain ⟨N, t, hN, ht, htr⟩ := h.clear_spectral_weights ha hne Fintype.card_pos hcard
  let d (i : Option I) := if m i = 0 then 0 else q i
  have hd (i) (hi : d i ≠ 0) : q i ≠ 0 ∧ m i ≠ 0 := by
    unfold d at hi
    split at hi
    · contradiction
    · exact ⟨hi, by assumption⟩
  have hf : (Function.support d).Finite := by
    apply ((htr.finite Fintype.card_pos hcard).insert none).subset
    rintro (_ | i) hi
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨?_, (hd _ hi).2⟩
      have hq' := hdom i (hd _ hi).1
      have hh : (t (some i) : ℂ) ≠ 0 := by rw [ht]; exact mul_ne_zero hq' (by exact_mod_cast hN)
      exact fun h0 => hh (by rw [h0, Nat.cast_zero])
  have h' : HasKPRegularWeightComparison l m d := by
    intro w hw tr
    have heq (i) : d i * tr i = q i * tr i := by
      by_cases hi : m i = 0 <;> simp [d, tr, hi]
    simp only [heq]
    exact hq w hw
  have he (i) (hi : spherical i) : d i = q i := by
    unfold d
    apply ite_eq_right
    rw [(hs i).2.1 hi]
    simp [weylTupleMultiset, Finset.univ_nonempty.ne_empty]
  have hresult := hasSum_kpRegular_sourceSpectrum l hl b m spherical hsp hs d (hf.image _)
    z (fun i hi => hz i (hd i hi).1 (hd i hi).2) (fun _ => 1) (fun _ => one_ne_zero)
    (fun w hw => by simpa only [one_mul] using h' w hw)
  rw [he none hsp] at hresult
  refine hresult.congr_fun fun i => ?_
  by_cases hi : spherical (some i)
  · rw [he (some i) hi]
  · simp [hi]

end Langlands.KazhdanPatterson
