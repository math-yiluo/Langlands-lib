import Langlands.Algebra.ArtinHasseWeights
import Mathlib.RingTheory.HahnSeries.Multiplication

/-! # Finite dependence of coordinates at a fixed rational exponent -/

noncomputable section

namespace Langlands.ArtinHasse

open OrderDual PowerSeries

/-- Sums of a bounded number of elements of a support, including the empty sum. -/
def sums (S : Set (OrderDual ℚ)) : ℕ → Set (OrderDual ℚ)
  | 0 => {0}
  | n+1 => {0} ∪ (fun z : OrderDual ℚ × OrderDual ℚ => z.1 + z.2) '' (S ×ˢ sums S n)

theorem sums_pwo {S : Set (OrderDual ℚ)} (hs : S.IsPWO) (n : ℕ) : (sums S n).IsPWO := by
  induction n with
  | zero => rw [sums]; exact (Set.finite_singleton _).isPWO
  | succ n ih =>
    rw [sums]
    exact (Set.finite_singleton _).isPWO.union ((hs.prod ih).image_of_monotone
      (fun _ _ h => add_le_add h.1 h.2))

private theorem mem_sums {S : Set (OrderDual ℚ)} {l : List ℚ} (hl : ∀ i ∈ l, toDual i ∈ S)
    {n : ℕ} (hn : l.length ≤ n) : toDual l.sum ∈ sums S n := by
  induction n generalizing l with
  | zero => simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn), sums]
  | succ n ih =>
    rw [sums]
    cases l with
    | nil => exact Or.inl rfl
    | cons i l =>
      exact Or.inr ⟨(toDual i, toDual l.sum),
        ⟨hl _ (List.mem_cons_self ..), ih (fun j hj => hl _ (List.mem_cons_of_mem _ hj))
          (Nat.le_of_succ_le_succ hn)⟩, rfl⟩

/-- Only finitely many exponents occur in sums of bounded length with a fixed total. -/
theorem finite_entries {S : Set (OrderDual ℚ)} (hs : S.IsPWO) (n : ℕ) (q : ℚ) :
    ∃ T : Set ℚ, T.Finite ∧ ∀ l : List ℚ, l.length ≤ n → l.sum = q →
      (∀ i ∈ l, toDual i ∈ S) → ∀ i ∈ l, i ∈ T := by
  classical
  let t := Finset.antidiagonal hs (sums_pwo hs n) (toDual q)
  refine ⟨_, t.finite_toSet.image (fun z => ofDual z.1), ?_⟩
  intro l hn hq hl i hi
  refine ⟨(toDual i, toDual (l.erase i).sum), Finset.mem_antidiagonal.mpr
    ⟨hl i hi, mem_sums (fun j hj => hl j (List.mem_of_mem_erase hj))
      ((List.length_erase_le ..).trans hn), ?_⟩, rfl⟩
  change toDual (i + (l.erase i).sum) = toDual q
  rw [← List.sum_cons, ← (List.perm_cons_erase hi).sum_eq, hq]

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- Coefficients in a fixed support, lying in `I` below the positive cutoff `δ`.
The step `w` is the exponent represented by index one. -/
structure Controlled (S : Set (OrderDual ℚ)) (I : Ideal R) (δ w : ℚ) (f : R⟦X⟧) : Prop where
  support : ∀ i : ℕ, 0 < i → coeff i f ≠ 0 → toDual (i*w) ∈ S
  small : ∀ i : ℕ, 0 < i → i*w < δ → coeff i f ∈ I

variable {S : Set (OrderDual ℚ)} {I : Ideal R} {δ w : ℚ} {f g : R⟦X⟧}

private theorem Controlled.term_mem (hf : Controlled S I δ w f) (hw : 0 < w) (hδ : 0 < δ)
    (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) (k : ℕ)
    (hk : (l.sum : ℚ) * w + k*δ ≤ l.length*δ) : term f l ∈ I^k := by
  induction l generalizing k with
  | nil =>
    simp only [List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul, zero_add] at hk
    have he : k = 0 := by
      by_contra h
      exact (not_lt.mpr hk) (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero h) hδ)
    rw [he, pow_zero, Ideal.one_eq_top]; trivial
  | cons i l ih =>
    have he := hl i (List.mem_cons_self ..)
    have ht := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hk
    change coeff i f * term f l ∈ I ^ k
    by_cases h : i*w < δ
    · cases k with
      | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
      | succ k =>
        rw [pow_succ']
        apply Ideal.mul_mem_mul (hf.small _ he h) (ih ht k _)
        rw [Nat.cast_succ] at hk
        have hi : 0 ≤ (i : ℚ) * w := by positivity
        linarith
    apply Ideal.mul_mem_left _ _ (ih ht k _)
    linarith

private theorem entries_of_ne (hf : Controlled S I δ w f) (hw : 0 < w) (hδ : 0 < δ)
    {k : ℕ} (hk : I^k = ⊥) {q : ℚ} {D : ℕ} (hD : q + k*δ < D*δ)
    {T : Set ℚ} (ht : ∀ l : List ℚ, l.length ≤ D → l.sum = q →
      (∀ i ∈ l, toDual i ∈ S) → ∀ i ∈ l, i ∈ T)
    (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) (hs : l.sum * w = q) (he : term f l ≠ 0) :
    ∀ i ∈ l, (i : ℚ)*w ∈ T := by
  have hlen : l.length ≤ D := by
    by_contra! h
    have hb : (l.sum : ℚ) * w + k*δ ≤ l.length*δ := by
      rw [hs]
      exact hD.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) hδ.le)
    have hm := hf.term_mem hw hδ l hl k hb
    rw [hk, Ideal.mem_bot] at hm
    exact he hm
  let r := l.map fun i : ℕ => (i : ℚ) * w
  have hr : r.sum = q := by
    unfold r
    rw [List.sum_map_mul_right, ← Nat.cast_list_sum, hs]
  have he' : ∀ j ∈ r, toDual j ∈ S := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    apply hf.support i (hl i hi)
    intro h
    exact he (List.prod_eq_zero (List.mem_map.mpr ⟨i, hi, h⟩))
  exact fun i hi => ht r (by simpa [r] using hlen) hr he' _ (List.mem_map.mpr ⟨i, hi, rfl⟩)

/-- A single finite set of rational exponents controls the coordinate at `q`
uniformly over all meshes `w` and all series satisfying the same support and
nilpotence conditions. -/
theorem finite_control (a : ℤ_[p] →+* R) (hs : S.IsPWO) (hδ : 0 < δ) (hI : IsNilpotent I)
    (q : ℚ) : ∃ T : Set ℚ, T.Finite ∧ ∀ {w : ℚ} {n : ℕ} {f g : R⟦X⟧},
      0 < w → 0 < n → (n : ℚ)*w = q → Controlled S I δ w f → Controlled S I δ w g →
      (∀ i : ℕ, 0 < i → i ≤ n → (i : ℚ)*w ∈ T → coeff i f = coeff i g) →
      coord a f n = coord a g n := by
  obtain ⟨k, hk⟩ := hI
  obtain ⟨D, hD⟩ := exists_nat_gt ((q + k*δ)/δ)
  obtain ⟨T, ht, he⟩ := finite_entries hs D q
  refine ⟨T, ht, ?_⟩
  intro w n f g hw hn hq hf hg hfg
  apply coord_congr a hn
  intro l hl hsum
  by_cases e : term f l = 0 ∧ term g l = 0
  · rw [e.1, e.2]
  have hl' : ∀ i ∈ l, 0 < i := fun i hi => (hl i hi).1
  have hs' : (l.sum : ℚ)*w = q := by rw [hsum, hq]
  have hw' : ∀ i ∈ l, (i : ℚ)*w ∈ T := by
    by_cases h : term f l = 0
    · exact entries_of_ne hg hw hδ hk ((div_lt_iff₀ hδ).mp hD) he l hl' hs'
        (fun h' => e ⟨h, h'⟩)
    exact entries_of_ne hf hw hδ hk ((div_lt_iff₀ hδ).mp hD) he l hl' hs' h
  exact congrArg List.prod (List.map_congr_left (fun i hi => hfg i (hl' i hi) (hl i hi).2 (hw' i hi)))

theorem Controlled.mul {U : Set (OrderDual ℚ)} (hf : Controlled S I δ w f)
    (hg : Controlled S I δ w g) (hw : 0 < w) (hs : 0 ∈ S)
    (ha : ∀ i j, i ∈ S → j ∈ S → i+j ∈ U) : Controlled U I δ w (f*g) := by
  constructor
  · intro n _ hn
    rw [coeff_mul] at hn
    obtain ⟨z, hz, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have hl := left_ne_zero_of_mul he
    have hr := right_ne_zero_of_mul he
    rw [← (show z.1 + z.2 = n by simpa using hz), Nat.cast_add, add_mul, toDual_add]
    apply ha
    · by_cases e : z.1 = 0
      · simpa [e] using hs
      exact hf.support _ (Nat.pos_of_ne_zero e) hl
    by_cases e : z.2 = 0
    · simpa [e] using hs
    exact hg.support _ (Nat.pos_of_ne_zero e) hr
  intro n hn he
  rw [coeff_mul]
  apply I.sum_mem
  intro z hz
  have hz' : z.1 + z.2 = n := by simpa using hz
  by_cases e : z.1 = 0
  · apply I.mul_mem_left _ (hg.small _ (by omega) _)
    rwa [show z.2 = n by omega]
  apply I.mul_mem_right _ (hf.small _ (Nat.pos_of_ne_zero e) _)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast (show z.1 ≤ n by omega)) hw.le) he

open Filter

/-- The rational step between adjacent indices on a denominator grid. -/
def mesh (p N : ℕ) : ℚ := ((p : ℚ)^N)⁻¹

theorem mesh_pos (p : ℕ) [Fact p.Prime] (N : ℕ) : 0 < mesh p N := by
  have hp := (Fact.out : p.Prime).pos
  unfold mesh
  positivity

theorem mesh_shift {i N : ℕ} (h : i ≤ N) : (↑(p^(N-i) : ℕ) : ℚ) * mesh p N = mesh p i := by
  have hp := (Fact.out : p.Prime).pos
  rw [mesh, mesh, Nat.cast_pow, show (p : ℚ)^N = p^(N-i)*(p : ℚ)^i by
    rw [← pow_add, Nat.sub_add_cancel h]]
  field_simp

theorem mesh_succ (p : ℕ) [Fact p.Prime] (N i : ℕ) :
    ↑(p*i : ℕ) * mesh p (N+1) = i * mesh p N := by
  have hp := (Fact.out : p.Prime).pos
  rw [mesh, mesh, Nat.cast_mul, pow_succ]
  field_simp

theorem eventually_on_mesh {q : ℚ} (h : ∃ i m : ℕ, q * (p : ℚ)^i = m) :
    ∀ᶠ N : ℕ in atTop, ∃ n : ℕ, n * mesh p N = q := by
  obtain ⟨i, m, hm⟩ := h
  filter_upwards [eventually_ge_atTop i] with N hN
  refine ⟨m * p^(N-i), ?_⟩
  rw [Nat.cast_mul, mul_assoc, mesh_shift hN, ← hm, mesh, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)), mul_one]

/-- Sample the coefficients indexed by the grid of step `p⁻ᴺ`. -/
def grid (p N : ℕ) (F : ℚ → R) : R⟦X⟧ := mk fun i => F (i * mesh p N)

@[simp] theorem grid_coeff (p N : ℕ) (F : ℚ → R) (i : ℕ) :
    coeff i (grid p N F) = F (i * mesh p N) := coeff_mk _ _

variable {F : ℚ → R}

theorem controlled_grid (p : ℕ) [Fact p.Prime] (N : ℕ)
    (hs : ∀ q, F q ≠ 0 → toDual q ∈ S) (hi : ∀ q, 0 < q → q < δ → F q ∈ I) :
    Controlled S I δ (mesh p N) (grid p N F) := by
  constructor
  · intro i _ h
    rw [grid_coeff] at h
    exact hs _ h
  intro i h e
  rw [grid_coeff]
  exact hi _ (mul_pos (by exact_mod_cast h) (mesh_pos _ _)) e

private theorem expanded_grid (p : ℕ) [Fact p.Prime] (N : ℕ)
    (hs : ∀ q, F q ≠ 0 → toDual q ∈ S) (hi : ∀ q, 0 < q → q < δ → F q ∈ I) :
    Controlled S I δ (mesh p (N+1)) (expand p (Fact.out : p.Prime).ne_zero (grid p N F)) := by
  constructor
  · intro i _ h
    by_cases hd : p ∣ i
    · obtain ⟨m, rfl⟩ := hd
      rw [coeff_expand_mul, grid_coeff] at h
      rw [mesh_succ]
      exact hs _ h
    exact (h (coeff_expand_of_not_dvd _ _ _ hd)).elim
  intro i h e
  by_cases hd : p ∣ i
  · obtain ⟨m, rfl⟩ := hd
    rw [coeff_expand_mul, grid_coeff, ← mesh_succ]
    exact hi _ (mul_pos (by exact_mod_cast h) (mesh_pos _ _)) e
  rw [coeff_expand_of_not_dvd _ _ _ hd]
  exact I.zero_mem

/-- Stabilization of the coordinate at `1/p^i` under refinement of the grid. -/
theorem grid_stable (a : ℤ_[p] →+* R) (hs : S.IsPWO) (hδ : 0 < δ) (hI : IsNilpotent I)
    (hsf : ∀ q, F q ≠ 0 → toDual q ∈ S) (hi : ∀ q, 0 < q → q < δ → F q ∈ I)
    (i : ℕ) : ∃ x : R, ∀ᶠ N : ℕ in atTop, coord a (grid p N F) (p^(N-i)) = x := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨T, ht, he⟩ := finite_control a hs hδ hI (mesh p i)
  have he' : ∀ᶠ N : ℕ in atTop, ∀ q ∈ T, (∃ j m : ℕ, q * (p : ℚ)^j = m) →
      ∃ n : ℕ, n * mesh p N = q := by
    apply (eventually_all_finite ht).mpr
    intro q _
    by_cases h : ∃ j m : ℕ, q * (p : ℚ)^j = m
    · exact (eventually_on_mesh h).mono (fun _ hn _ => hn)
    exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨M, hM⟩ := eventually_atTop.1 (he'.and (eventually_ge_atTop i))
  refine ⟨coord a (grid p M F) (p^(M-i)), ?_⟩
  filter_upwards [eventually_ge_atTop M] with N hN
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    obtain ⟨ht', hNi⟩ := hM N hN
    rw [← ih, ← coord_expand a _ hp.ne_zero (pow_pos hp.pos (N-i)),
      show p * p^(N-i) = p^(N+1-i) by rw [← pow_succ', show N+1-i = N-i+1 by omega]]
    apply he (mesh_pos p _) (pow_pos hp.pos _) (mesh_shift (by omega))
      (controlled_grid p _ hsf hi) (expanded_grid p _ hsf hi)
    intro j _ _ hj
    obtain ⟨m, hm⟩ := ht' _ hj ⟨N+1, j, by
      rw [mesh, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)), mul_one]⟩
    have e : j = p*m := by
      rw [← mesh_succ] at hm
      exact_mod_cast (mul_right_cancel₀ (mesh_pos p (N+1)).ne' hm).symm
    rw [e, coeff_expand_mul, grid_coeff, grid_coeff, mesh_succ]

end Langlands.ArtinHasse
