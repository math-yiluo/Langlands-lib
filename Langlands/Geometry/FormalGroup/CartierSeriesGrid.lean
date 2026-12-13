import Langlands.Algebra.ArtinHasseSupport
import Langlands.Geometry.FormalGroup.CartierSeries

/-! # Restriction of Cartier series to denominator grids -/

noncomputable section

namespace Langlands.DieudonneCovectors.CartierSeries

open ArtinHasse Filter OrderDual

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
  {x y : C p R}

/-- A normalized series whose coefficients at sufficiently small positive
exponents lie in a common nilpotent ideal. -/
structure Projectable (x : C p R) : Prop where
  one : coeff x 0 = 1
  tail : ∃ (I : Ideal R) (δ : ℚ), IsNilpotent I ∧ 0 < δ ∧
    ∀ q, 0 < q → q < δ → coeff x q ∈ I

theorem coeff_mul_zero (x y : C p R) : coeff (x*y) 0 = coeff x 0 * coeff y 0 := by
  rw [coeff_mul _ _ (by exact_mod_cast (Fact.out : p.Prime).pos), finsum_eq_single _ 0,
    sub_zero]
  intro t ht
  by_contra he
  have h := (allowed_of_ne (left_ne_zero_of_mul he)).1
  have h' := (allowed_of_ne (right_ne_zero_of_mul he)).1
  exact ht (by linarith)

omit [Fact p.Prime] in
theorem mul_small {I : Ideal R} {δ : ℚ}
    (hx : ∀ q, 0 < q → q < δ → coeff x q ∈ I) (hy : ∀ q, 0 < q → q < δ → coeff y q ∈ I)
    (q : ℚ) (hq : 0 < q) (he : q < δ) : coeff (x*y) q ∈ I := by
  by_cases hp : q < p
  · rw [coeff_mul _ _ hp, finsum_eq_sum_of_support_subset _
      (s := (finite_pairs x y q).toFinset) (by
        intro i hi
        exact ((finite_pairs x y q).mem_toFinset).mpr ⟨left_ne_zero_of_mul hi, right_ne_zero_of_mul hi⟩)]
    apply I.sum_mem
    intro i hi
    obtain ⟨ha, hb⟩ := ((finite_pairs x y q).mem_toFinset).mp hi
    have hl := (allowed_of_ne ha).1
    have hr := (allowed_of_ne hb).1
    by_cases h : i = 0
    · exact I.mul_mem_left _ (hy _ (by linarith) (by linarith))
    exact I.mul_mem_right _ (hx _ (lt_of_le_of_ne hl (Ne.symm h)) (by linarith))
  rw [coeff_of_ge _ (le_of_not_gt hp)]
  exact I.zero_mem

namespace Projectable

omit [Fact p.Prime] in
theorem common (hx : Projectable x) (hy : Projectable y) :
    ∃ (I : Ideal R) (δ : ℚ), IsNilpotent I ∧ 0 < δ ∧
      (∀ q, 0 < q → q < δ → coeff x q ∈ I) ∧ (∀ q, 0 < q → q < δ → coeff y q ∈ I) := by
  obtain ⟨I, a, ⟨m, hm⟩, ha, he⟩ := hx.tail
  obtain ⟨J, b, ⟨n, hn⟩, hb, hf⟩ := hy.tail
  refine ⟨I ⊔ J, min a b, ⟨m+n, ?_⟩, lt_min ha hb,
    fun q h hq => (le_sup_left : I ≤ I ⊔ J) (he q h (lt_min_iff.mp hq).1),
    fun q h hq => (le_sup_right : J ≤ I ⊔ J) (hf q h (lt_min_iff.mp hq).2)⟩
  apply le_antisymm _ bot_le
  have h := Ideal.sup_pow_add_le_pow_sup_pow (I := I) (J := J) (n := m) (m := n)
  rw [hm, hn, sup_idem] at h
  exact h

theorem mul (hx : Projectable x) (hy : Projectable y) : Projectable (x*y) := by
  obtain ⟨I, δ, hI, hδ, he, hf⟩ := hx.common hy
  exact ⟨by rw [coeff_mul_zero, hx.one, hy.one, one_mul], I, δ, hI, hδ, mul_small he hf⟩

end Projectable

/-- At each fixed exponent below the truncation bound, multiplication of
sufficiently fine grid restrictions computes the true coefficient. -/
theorem eventually_grid_mul (x y : C p R) {q : ℚ} (hq : q < p) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, n * mesh p N = q →
      PowerSeries.coeff n (grid p N (coeff x) * grid p N (coeff y)) = coeff (x*y) q := by
  classical
  have he : ∀ᶠ N : ℕ in atTop, ∀ i ∈ {i : ℚ | coeff x i ≠ 0 ∧ coeff y (q - i) ≠ 0},
      ∃ j : ℕ, j * mesh p N = i := by
    apply (eventually_all_finite (finite_pairs x y q)).mpr
    exact fun i hi => eventually_on_mesh (allowed_of_ne hi.1).2
  filter_upwards [he] with N hN
  intro n hn
  let t := Finset.HasAntidiagonal.antidiagonal n
  let π := fun z : ℕ × ℕ => z.1 * mesh p N
  have hw := mesh_pos p N
  have ht (z) (hz : z ∈ t) : z.1 + z.2 = n := by simpa [t] using hz
  have hπ (z) (hz : z ∈ t) : q - π z = z.2 * mesh p N := by
    rw [← hn, ← ht z hz, Nat.cast_add, add_mul, add_sub_cancel_left]
  rw [coeff_mul _ _ hq, finsum_eq_sum_of_support_subset _ (s := t.image π) ?_]
  · rw [PowerSeries.coeff_mul, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro z hz
      rw [grid_coeff, grid_coeff, hπ z hz]
    intro u hu v hv huv
    have e : u.1 = v.1 := by exact_mod_cast mul_right_cancel₀ hw.ne' huv
    have h₁ := ht u hu
    have h₂ := ht v hv
    exact Prod.ext e (by omega)
  intro i hi
  change coeff x i * coeff y (q-i) ≠ 0 at hi
  obtain ⟨j, hj⟩ := hN i ⟨left_ne_zero_of_mul hi, right_ne_zero_of_mul hi⟩
  have hle : j ≤ n := by
    have h := (allowed_of_ne (right_ne_zero_of_mul hi)).1
    have e : (j : ℚ) * mesh p N ≤ n * mesh p N := by rw [hj, hn]; linarith
    exact_mod_cast (le_of_mul_le_mul_right e hw)
  exact Finset.mem_image.mpr ⟨(j,n-j), by simp [t, Nat.add_sub_of_le hle], hj⟩

theorem mesh_lt (p : ℕ) [Fact p.Prime] (i : ℕ) : mesh p i < p := by
  have hp : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact lt_of_le_of_lt (inv_le_one_of_one_le₀ (one_le_pow₀ hp.le)) hp

/-- The selected coordinate agrees eventually whether one multiplies before
or after sampling. -/
theorem Projectable.eventually_coord_mul (hx : Projectable x) (hy : Projectable y)
    (a : ℤ_[p] →+* R) (i : ℕ) :
    ∀ᶠ N : ℕ in atTop, coord a (grid p N (coeff x) * grid p N (coeff y)) (p^(N-i)) =
      coord a (grid p N (coeff (x*y))) (p^(N-i)) := by
  obtain ⟨I, δ, hI, hδ, he, hf⟩ := hx.common hy
  let supp := fun z : C p R => Function.support fun q : OrderDual ℚ => coeff z (ofDual q)
  let S := ({0} : Set (OrderDual ℚ)) ∪ supp x ∪ supp y
  let U := (fun z : OrderDual ℚ × OrderDual ℚ => z.1 + z.2) '' (S ×ˢ S) ∪ supp (x*y)
  have hs : S.IsPWO := ((Set.finite_singleton _).isPWO.union (support_pwo x)).union (support_pwo y)
  have hu : U.IsPWO := ((hs.prod hs).image_of_monotone
    (f := fun z => z.1 + z.2) (fun _ _ h => add_le_add h.1 h.2)).union (support_pwo _)
  obtain ⟨T, ht, hctrl⟩ := finite_control a hu hδ hI (mesh p i)
  have hall : ∀ᶠ N : ℕ in atTop, ∀ q ∈ T, q < p → ∀ n : ℕ, n * mesh p N = q →
      PowerSeries.coeff n (grid p N (coeff x) * grid p N (coeff y)) = coeff (x*y) q := by
    apply (eventually_all_finite ht).mpr
    intro q _
    by_cases h : q < p
    · exact (eventually_grid_mul x y h).mono (fun _ hN _ => hN)
    exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hall, eventually_ge_atTop i] with N hN hi
  have hc : Controlled S I δ (mesh p N) (grid p N (coeff x)) :=
    controlled_grid p N (fun _ h => Or.inl (Or.inr h)) he
  have hd : Controlled S I δ (mesh p N) (grid p N (coeff y)) :=
    controlled_grid p N (fun _ h => Or.inr h) hf
  apply hctrl (mesh_pos p _) (pow_pos (Fact.out : p.Prime).pos _) (mesh_shift hi)
    (hc.mul hd (mesh_pos p _) (Or.inl (Or.inl rfl))
      (fun r s hr hs => Or.inl ⟨(r,s), ⟨hr,hs⟩, rfl⟩))
    (controlled_grid p _ (fun _ h => Or.inr h) (mul_small he hf))
  intro j _ hj hjT
  have hq : j * mesh p N < p := by
    apply lt_of_le_of_lt _ (mesh_lt p i)
    rw [← mesh_shift hi]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (mesh_pos p N).le
  rw [grid_coeff, hN _ hjT hq _ rfl]
  rfl

end Langlands.DieudonneCovectors.CartierSeries
