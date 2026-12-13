import Langlands.Geometry.FormalGroup.CartierSeriesProjection

/-! # Detecting the identity by the Cartier projection and norms -/

namespace Langlands.DieudonneCovectors.CartierSeries

open ArtinHasse Filter

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] {x : C p R}

/-- At each allowed positive exponent below the cutoff outside the sequence
`1, 1/p, …`, a product of weighted copies is trivial. The number of factors
is invertible, and the weights fix the constant and selected coefficients. -/
def HasTrivialNorms (x : C p R) (f : R →+* S) : Prop :=
  ∀ s : ℚ, 0 < s → s < p → Allowed p s → (∀ i, s ≠ mesh p i) →
    ∃ d : ℕ, IsUnit (d : S) ∧ ∃ v : Fin d → C p S, (∏ i, v i) = 1 ∧
      ∀ i, ∃ w : ℚ → S, w 0 = 1 ∧ w s = 1 ∧ ∀ t, coeff (v i) t = w t * f (coeff x t)

private theorem coeff_mul_linear {y : C p R} (hx : coeff x 0 = 1) (hy : coeff y 0 = 1)
    {t : ℚ} (ht : 0 < t) (htp : t < p)
    (h : ∀ q r : ℚ, 0 < q → 0 < r → q + r = t → coeff x q * coeff y r = 0) :
    coeff (x * y) t = coeff x t + coeff y t := by
  rw [coeff_mul _ _ htp, finsum_eq_sum_of_support_subset _ (s := {0, t}) ?_]
  · simp [ht.ne, hx, hy, add_comm]
  intro q hq
  change coeff x q * coeff y (t - q) ≠ 0 at hq
  apply Finset.mem_insert.mpr
  rw [Finset.mem_singleton]
  by_contra! hne
  have h₁ := (allowed_of_ne (left_ne_zero_of_mul hq)).1
  have h₂ := (allowed_of_ne (right_ne_zero_of_mul hq)).1
  exact hq (h q (t-q) (lt_of_le_of_ne h₁ hne.1.symm)
    (lt_of_le_of_ne h₂ (Ne.symm (sub_ne_zero.mpr hne.2.symm))) (by ring))

variable [Fact p.Prime]

private theorem coeff_prod_linear {d : ℕ} (v : Fin d → C p S)
    (hv : ∀ i, coeff (v i) 0 = 1) {s : ℚ} (hsp : s < p)
    (h : ∀ i j, ∀ q r : ℚ, 0 < q → 0 < r → q + r ≤ s → coeff (v i) q * coeff (v j) r = 0)
    (u : Finset (Fin d)) : coeff (∏ i ∈ u, v i) 0 = 1 ∧
      ∀ t : ℚ, 0 < t → t ≤ s → coeff (∏ i ∈ u, v i) t = ∑ i ∈ u, coeff (v i) t := by
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun t ht _ => ?_⟩
    simp [ht.ne']
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi]
    refine ⟨by rw [coeff_mul_zero, hv, ih.1, one_mul], fun t ht hts => ?_⟩
    rw [Finset.sum_insert hi, coeff_mul_linear (hv i) ih.1 ht (hts.trans_lt hsp) ?_, ih.2 t ht hts]
    intro q r hq hr he
    rw [ih.2 r hr (by linarith), Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => h i j q r hq hr (he.le.trans hts)

private theorem contract_map (f : R →+* S) (l : S →+ R)
    (hl : ∀ a b, l (f a * b) = a * l b) (hf : ∀ a, l (f a) = a)
    {J : Ideal R} {a : R} (h : f a ∈ J.map f) : a ∈ J := by
  have he : ∀ b : S, b ∈ J.map f → ∀ c : S, l (b * c) ∈ J := by
    intro b hb
    change b ∈ Submodule.span S (f '' (J : Set R)) at hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨z, hz, rfl⟩ := hb
      intro c
      rw [hl]
      exact J.mul_mem_right _ hz
    | zero => simp
    | add b b' _ _ ih ih' =>
      intro c
      rw [add_mul, map_add]
      exact J.add_mem (ih c) (ih' c)
    | smul a b _ ih =>
      intro c
      rw [smul_eq_mul, mul_comm a, mul_assoc]
      exact ih _
  simpa only [mul_one, hf] using he _ h 1

private theorem coeff_mem_of_norm (hx : Projectable x) {f : R →+* S} (l : S →+ R)
    (hl : ∀ a b, l (f a * b) = a * l b) (hf : ∀ a, l (f a) = a) (hn : HasTrivialNorms x f)
    {J : Ideal R} {s : ℚ} (hs : 0 < s) (hsp : s < p) (ha : Allowed p s)
    (hne : ∀ i, s ≠ mesh p i)
    (h : ∀ q r : ℚ, 0 < q → 0 < r → q + r ≤ s → coeff x q * coeff x r ∈ J) :
    coeff x s ∈ J := by
  obtain ⟨d, hd, v, hv, hw⟩ := hn s hs hsp ha hne
  choose w hw₀ hws hw using hw
  let g := Ideal.Quotient.mk (J.map f)
  let u := fun i => map p g (v i)
  have he (i) (t) : coeff (u i) t = g (w i t * f (coeff x t)) := by
    rw [← hw, show u i = map p g (v i) from rfl, coeff_map]
  have hu : ∏ i, u i = 1 := by
    dsimp only [u]
    rw [← map_prod, hv, map_one]
  have hu₀ (i) : coeff (u i) 0 = 1 := by rw [he, hx.one, map_one, hw₀, one_mul, map_one]
  have hus (i) : coeff (u i) s = g (f (coeff x s)) := by rw [he, hws, one_mul]
  have hm (i j) (q r : ℚ) (hq : 0 < q) (hr : 0 < r) (heq : q+r ≤ s) :
      coeff (u i) q * coeff (u j) r = 0 := by
    rw [he, he, ← map_mul, mul_mul_mul_comm, ← map_mul f, map_mul g,
      show g (f (coeff x q * coeff x r)) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f (h q r hq hr heq)), mul_zero]
  have hz := (coeff_prod_linear u hu₀ hsp hm Finset.univ).2 s hs le_rfl
  rw [hu, coeff_one, ite_eq_right hs.ne'] at hz
  simp only [hus, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
  apply contract_map f l hl hf
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (hd.map g).mul_right_eq_zero.mp
  rw [map_natCast]
  exact hz.symm

variable [CharP R p]

private theorem coeff_mem_of_project (hx : Projectable x) (hz : hx.project = 0)
    {J : Ideal R} (i : ℕ)
    (h : ∀ q r : ℚ, 0 < q → 0 < r → q + r ≤ mesh p i → coeff x q * coeff x r ∈ J) :
    coeff x (mesh p i) ∈ J := by
  obtain ⟨N, he, hi⟩ := ((hx.eventually_coord i).and (eventually_ge_atTop i)).exists
  have hn := pow_pos (Fact.out : p.Prime).pos (N-i)
  have hm := mesh_shift (p := p) hi
  suffices hh : PowerSeries.coeff (p^(N-i)) (grid p N (coeff x)) -
      coord (reduce p R) (grid p N (coeff x)) (p^(N-i)) ∈ J by
    rw [he, hz, WittCovector.Full.coeff_zero, sub_zero, grid_coeff, hm] at hh
    exact hh
  apply coord_sub_mem _ hn
  rintro (_|⟨a, _|⟨b, l⟩⟩) hlen hpos hsum
  · simp at hlen
  · simp at hlen
  have ha := (hpos a (by simp)).1
  have hb := (hpos b (by simp)).1
  have hab : a + b ≤ p^(N-i) := by simp only [List.sum_cons] at hsum; omega
  simp only [term, List.map_cons, List.prod_cons, grid_coeff]
  rw [← mul_assoc]
  apply J.mul_mem_right
  apply h _ _ (mul_pos (by exact_mod_cast ha) (mesh_pos p N))
    (mul_pos (by exact_mod_cast hb) (mesh_pos p N))
  rw [← add_mul, ← hm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (mesh_pos p N).le

/-- The Artin–Hasse projection detects the identity among normalized series
with nilpotent tail and trivial norms over a split scalar extension. -/
theorem Projectable.eq_one_of_project_eq_zero (hx : Projectable x) (hz : hx.project = 0)
    (f : R →+* S) (l : S →+ R) (hl : ∀ a b, l (f a * b) = a * l b) (hf : ∀ a, l (f a) = a)
    (hn : HasTrivialNorms x f) : x = 1 := by
  have step (J : Ideal R) (s : ℚ) (hs : 0 < s)
      (h : ∀ q r : ℚ, 0 < q → 0 < r → q + r ≤ s → coeff x q * coeff x r ∈ J) :
      coeff x s ∈ J := by
    by_cases hsp : s < p
    · by_cases he : ∃ i, s = mesh p i
      · obtain ⟨i, rfl⟩ := he
        exact coeff_mem_of_project hx hz i h
      by_cases hne : coeff x s = 0
      · rw [hne]; exact J.zero_mem
      exact coeff_mem_of_norm hx l hl hf hn hs hsp (allowed_of_ne hne) (not_exists.mp he) h
    rw [coeff_of_ge _ (le_of_not_gt hsp)]
    exact J.zero_mem
  obtain ⟨I, δ, ⟨m, hm⟩, hδ, ht⟩ := hx.tail
  have small (n : ℕ) (s : ℚ) (hs : 0 < s) (h : s < (n : ℚ) * δ) : coeff x s ∈ I := by
    induction n generalizing s with
    | zero => simp only [Nat.cast_zero, zero_mul] at h; exact (hs.not_ge h.le).elim
    | succ n ih =>
      apply step I s hs
      intro q r hq hr he
      by_cases hqδ : q < δ
      · exact I.mul_mem_right _ (ht q hq hqδ)
      rw [Nat.cast_succ, add_mul, one_mul] at h
      exact I.mul_mem_left _ (ih r hr (by linarith))
  have all_mem (s : ℚ) (hs : 0 < s) : coeff x s ∈ I := by
    obtain ⟨n, hn⟩ := exists_nat_gt (s / δ)
    exact small n s hs ((div_lt_iff₀ hδ).mp hn)
  have powers (n : ℕ) (s : ℚ) (hs : 0 < s) : coeff x s ∈ I^n := by
    induction n generalizing s with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      apply step _ s hs
      exact fun q r hq hr _ => Ideal.mul_mem_mul (ih q hq) (all_mem r hr)
  apply ext
  intro q
  rw [coeff_one]
  split
  · subst q; exact hx.one
  rename_i hq
  by_contra hne
  have he := powers m q (lt_of_le_of_ne (allowed_of_ne hne).1 (Ne.symm hq))
  rw [hm, Ideal.zero_eq_bot, Ideal.mem_bot] at he
  exact hne he

end Langlands.DieudonneCovectors.CartierSeries
