import Langlands.Combinatorics.CyclicGapIdentityStatement
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Common
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An alternating sum over the subsets of a cycle

This module proves `CyclicGapIdentityStatement`. The sum over all nonempty subsets is first
rewritten, by translating each subset by its least element, as a sum over the subsets containing
`0` weighted by their wrap-around gap. Splitting off the first gap gives a convolution recursion,
which is solved with formal power series.
-/

noncomputable section

open Finset

namespace Langlands.Combinatorics

namespace CyclicGapIdentity

/-! ### The weights -/

/-- The weight `1 / ∏_{k=1}^{g} (Q^k - 1)` of a gap of length `g`. -/
def gapWeight (Q : ℝ) (g : ℕ) : ℝ := (unnormalizedQFactorial Q g)⁻¹

theorem unnormalizedQFactorial_zero (Q : ℝ) : unnormalizedQFactorial Q 0 = 1 := by
  simp [unnormalizedQFactorial]

theorem unnormalizedQFactorial_succ (Q : ℝ) (n : ℕ) :
    unnormalizedQFactorial Q (n + 1) = unnormalizedQFactorial Q n * (Q ^ (n + 1) - 1) := by
  unfold unnormalizedQFactorial
  rw [prod_Icc_succ_top (by omega)]

theorem pow_sub_one_pos {Q : ℝ} (hQ : 1 < Q) {k : ℕ} (hk : 0 < k) : 0 < Q ^ k - 1 :=
  sub_pos.mpr (one_lt_pow₀ hQ hk.ne')

theorem unnormalizedQFactorial_pos {Q : ℝ} (hQ : 1 < Q) (n : ℕ) :
    0 < unnormalizedQFactorial Q n := by
  induction n with
  | zero => rw [unnormalizedQFactorial_zero]; exact one_pos
  | succ n ih =>
    rw [unnormalizedQFactorial_succ]
    exact mul_pos ih (pow_sub_one_pos hQ n.succ_pos)

theorem gapWeight_zero (Q : ℝ) : gapWeight Q 0 = 1 := by
  simp [gapWeight, unnormalizedQFactorial_zero]

/-- For `Q > 1`, `Q^(n+1) w(n+1) = w(n+1) + w(n)`. -/
theorem pow_mul_gapWeight_succ {Q : ℝ} (hQ : 1 < Q) (n : ℕ) :
    Q ^ (n + 1) * gapWeight Q (n + 1) = gapWeight Q (n + 1) + gapWeight Q n := by
  have h1 := unnormalizedQFactorial_pos hQ n
  have h2 := pow_sub_one_pos hQ n.succ_pos
  unfold gapWeight
  rw [unnormalizedQFactorial_succ]
  field_simp
  ring

/-! ### Solving the convolution recursion -/

open PowerSeries in
/-- For `Q > 1`, a sequence `Y` with `Y 0 = 0` and `∑_{g ≤ m} w(g) Y(m - g) = m w(m)` for all `m` is
`Y m = (-1)^(m-1) / (Q^m - 1)` for `m > 0`. -/
theorem eq_of_convolution {Q : ℝ} (hQ : 1 < Q) (Y : ℕ → ℝ) (hY0 : Y 0 = 0)
    (hrec : ∀ m, ∑ g ∈ range (m + 1), gapWeight Q g * Y (m - g) = m * gapWeight Q m) :
    ∀ n : ℕ, Y (n + 1) = (-1) ^ n / (Q ^ (n + 1) - 1) := by
  set F : PowerSeries ℝ := PowerSeries.mk (gapWeight Q) with hF
  set E : PowerSeries ℝ := PowerSeries.mk Y with hE
  set DF : PowerSeries ℝ := PowerSeries.mk fun n => (n : ℝ) * gapWeight Q n with hDF
  have hFE : F * E = DF := by
    ext n
    rw [coeff_mul, hDF, coeff_mk, ← hrec n,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j E)]
    simp [hF, hE]
  have h1 : rescale Q F = (1 + X) * F := by
    ext n
    rcases n with _ | n
    · simp [hF, gapWeight_zero]
    · rw [coeff_rescale, add_mul, one_mul, map_add, coeff_succ_X_mul, hF, coeff_mk, coeff_mk,
        pow_mul_gapWeight_succ hQ]
  have h2 : rescale Q DF = X * F + (1 + X) * DF := by
    ext n
    rcases n with _ | n
    · simp [hDF, hF]
    · rw [coeff_rescale, add_mul, one_mul, map_add, map_add, coeff_succ_X_mul,
        coeff_succ_X_mul, hDF, hF, coeff_mk, coeff_mk, coeff_mk]
      have := pow_mul_gapWeight_succ hQ n
      push_cast
      linear_combination ((n : ℝ) + 1) * this
  have hFne : F ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp [hF, gapWeight_zero] at this
  have key : F * ((1 + X) * rescale Q E) = F * (X + (1 + X) * E) := by
    calc F * ((1 + X) * rescale Q E) = rescale Q F * rescale Q E := by rw [h1]; ring
      _ = rescale Q (F * E) := (map_mul _ _ _).symm
      _ = X * F + (1 + X) * DF := by rw [hFE, h2]
      _ = F * (X + (1 + X) * E) := by rw [← hFE]; ring
  have key' := mul_left_cancel₀ hFne key
  have hcoeff : ∀ n : ℕ, Q ^ (n + 1) * Y (n + 1) + Q ^ n * Y n =
      (if n = 0 then 1 else 0) + Y (n + 1) + Y n := by
    intro n
    have := congrArg (coeff (n + 1)) key'
    simp only [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_rescale, coeff_X, hE,
      coeff_mk] at this
    by_cases hn : n = 0
    · subst hn
      simp only [zero_add, ite_true, pow_zero, one_mul] at this ⊢
      linarith
    · rw [ite_eq_right (show ¬ (n + 1 = 1) by omega)] at this
      rw [ite_eq_right hn]
      linarith
  intro n
  induction n with
  | zero =>
    have := hcoeff 0
    rw [hY0] at this
    simp only [zero_add, pow_zero, pow_one, ite_true, mul_zero, add_zero] at this ⊢
    rw [eq_div_iff (by linarith)]
    linear_combination this
  | succ n ih =>
    have := hcoeff (n + 1)
    have h := pow_sub_one_pos hQ (k := n + 1 + 1) (by omega)
    have h' := pow_sub_one_pos hQ (k := n + 1) (by omega)
    have hy : (Q ^ (n + 1) - 1) * Y (n + 1) = (-1) ^ n := by
      rw [ih]; field_simp
    rw [ite_eq_right (show ¬ (n + 1 = 0) by omega)] at this
    rw [eq_div_iff h.ne', pow_succ (-1 : ℝ) n]
    linear_combination this - hy

/-! ### Cyclic gaps -/

/-- For `t ⊆ range m`, if `u` is the next element of `t` after `s`, the cyclic gap at `s` is
`u - s`. -/
theorem cyclicGap_eq_of_next {m : ℕ} {t : Finset ℕ} (ht : t ⊆ range m) {s u : ℕ}
    (hu : u ∈ t) (hsu : s < u) (hnext : ∀ v ∈ t, s < v → u ≤ v) :
    cyclicGap m t s = u - s := by
  have hum : u < m := mem_range.mp (ht hu)
  unfold cyclicGap
  refine IsLeast.csInf_eq ⟨⟨by omega, ?_⟩, ?_⟩
  · rw [show s + (u - s) = u by omega, Nat.mod_eq_of_lt hum]
    exact hu
  · rintro k ⟨hk, hkt⟩
    by_contra hlt
    rw [Nat.mod_eq_of_lt (by omega)] at hkt
    have := hnext _ hkt (by omega)
    omega

/-- For `t ⊆ range m`, at the largest element `s` of `t`, whose least element is `a`, the cyclic
gap is `m - s + a`. -/
theorem cyclicGap_eq_of_max {m : ℕ} {t : Finset ℕ} (ht : t ⊆ range m) {s a : ℕ} (hs : s ∈ t)
    (ha : a ∈ t) (hmax : ∀ v ∈ t, v ≤ s) (hmin : ∀ v ∈ t, a ≤ v) :
    cyclicGap m t s = m - s + a := by
  have hsm : s < m := mem_range.mp (ht hs)
  have ham : a < m := mem_range.mp (ht ha)
  unfold cyclicGap
  refine IsLeast.csInf_eq ⟨⟨by omega, ?_⟩, ?_⟩
  · rw [show s + (m - s + a) = a + m * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ham]
    exact ha
  · rintro k ⟨hk, hkt⟩
    by_contra hlt
    by_cases hsk : s + k < m
    · rw [Nat.mod_eq_of_lt hsk] at hkt
      have := hmax _ hkt
      omega
    · rw [show s + k = (s + k - m) + m * 1 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)] at hkt
      have := hmin _ hkt
      omega

theorem exists_next {t : Finset ℕ} {s : ℕ} (h : ∃ v ∈ t, s < v) :
    ∃ u ∈ t, s < u ∧ ∀ v ∈ t, s < v → u ≤ v := by
  classical
  have hne : (t.filter (s < ·)).Nonempty := by
    obtain ⟨v, hv, hsv⟩ := h
    exact ⟨v, mem_filter.mpr ⟨hv, hsv⟩⟩
  have hmem := mem_filter.mp (min'_mem _ hne)
  exact ⟨_, hmem.1, hmem.2, fun v hv hsv => min'_le _ _ (mem_filter.mpr ⟨hv, hsv⟩)⟩

/-- Translating a set by `a` without wrapping around does not change its cyclic gaps. -/
theorem cyclicGap_image_add {m : ℕ} {t : Finset ℕ} (a : ℕ) (ht : ∀ s ∈ t, s + a < m) {s : ℕ}
    (hs : s ∈ t) : cyclicGap m (t.image (· + a)) (s + a) = cyclicGap m t s := by
  have ht' : t ⊆ range m := fun v hv => mem_range.mpr (by have := ht v hv; omega)
  have hta : t.image (· + a) ⊆ range m := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (ht w hw)
  by_cases h : ∃ v ∈ t, s < v
  · obtain ⟨u, hu, hsu, hnext⟩ := exists_next h
    have hnext' : ∀ v ∈ t.image (· + a), s + a < v → u + a ≤ v := by
      intro v hv hsv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      have := hnext w hw (by omega)
      omega
    rw [cyclicGap_eq_of_next ht' hu hsu hnext,
      cyclicGap_eq_of_next hta (mem_image_of_mem _ hu) (by omega) hnext']
    omega
  · push Not at h
    have hne : t.Nonempty := ⟨s, hs⟩
    have hbmin : ∀ v ∈ t, t.min' hne ≤ v := fun v hv => min'_le _ _ hv
    have hmax' : ∀ v ∈ t.image (· + a), v ≤ s + a := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      have := h w hw
      omega
    have hmin' : ∀ v ∈ t.image (· + a), t.min' hne + a ≤ v := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      have := hbmin w hw
      omega
    rw [cyclicGap_eq_of_max ht' hs (min'_mem _ hne) h hbmin,
      cyclicGap_eq_of_max hta (mem_image_of_mem _ hs) (mem_image_of_mem _ (min'_mem _ hne))
        hmax' hmin']
    have := ht s hs
    omega

theorem insert_zero_image_subset {m g : ℕ} {t : Finset ℕ} (hgm : g ≤ m) (hg : 1 ≤ g)
    (ht : t ⊆ range (m - g)) : insert 0 (t.image (g + ·)) ⊆ range m := by
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · exact mem_range.mpr (by omega)
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    have := mem_range.mp (ht hw)
    exact mem_range.mpr (by omega)

theorem zero_notMem_image_add {g : ℕ} (hg : 1 ≤ g) (t : Finset ℕ) : 0 ∉ t.image (g + ·) := by
  intro h
  obtain ⟨w, -, hw⟩ := mem_image.mp h
  omega

/-- For `1 ≤ g ≤ m` and `0 ∈ t ⊆ range (m - g)`, the first gap of `{0} ∪ (g + t)` is `g`. -/
theorem cyclicGap_insert_zero_zero {m g : ℕ} {t : Finset ℕ} (hgm : g ≤ m) (hg : 1 ≤ g)
    (ht : t ⊆ range (m - g)) (h0 : 0 ∈ t) :
    cyclicGap m (insert 0 (t.image (g + ·))) 0 = g := by
  have hgmem : g ∈ insert 0 (t.image (g + ·)) :=
    mem_insert_of_mem (mem_image.mpr ⟨0, h0, by simp⟩)
  rw [cyclicGap_eq_of_next (insert_zero_image_subset hgm hg ht) hgmem (by omega)]
  · omega
  · intro v hv h0v
    rcases mem_insert.mp hv with rfl | hv
    · omega
    · obtain ⟨w, -, rfl⟩ := mem_image.mp hv
      omega

/-- For `1 ≤ g ≤ m` and `0 ∈ t ⊆ range (m - g)`, the gaps of `{0} ∪ (g + t)` modulo `m` at the
points of `g + t` are those of `t` modulo `m - g`. -/
theorem cyclicGap_insert_zero_add {m g : ℕ} {t : Finset ℕ} (hgm : g ≤ m) (hg : 1 ≤ g)
    (ht : t ⊆ range (m - g)) (h0 : 0 ∈ t) {s : ℕ} (hs : s ∈ t) :
    cyclicGap m (insert 0 (t.image (g + ·))) (g + s) = cyclicGap (m - g) t s := by
  have hT := insert_zero_image_subset hgm hg ht
  by_cases h : ∃ v ∈ t, s < v
  · obtain ⟨u, hu, hsu, hnext⟩ := exists_next h
    have hnext' : ∀ v ∈ insert 0 (t.image (g + ·)), g + s < v → g + u ≤ v := by
      intro v hv hsv
      rcases mem_insert.mp hv with rfl | hv
      · omega
      · obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
        have := hnext w hw (by omega)
        omega
    rw [cyclicGap_eq_of_next ht hu hsu hnext,
      cyclicGap_eq_of_next hT (mem_insert_of_mem (mem_image_of_mem _ hu)) (by omega) hnext']
    omega
  · push Not at h
    have hmax' : ∀ v ∈ insert 0 (t.image (g + ·)), v ≤ g + s := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · omega
      · obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
        have := h w hw
        omega
    rw [cyclicGap_eq_of_max ht hs h0 h (fun v _ => Nat.zero_le v),
      cyclicGap_eq_of_max hT (mem_insert_of_mem (mem_image_of_mem _ hs)) (mem_insert_self _ _)
        hmax' (fun v _ => Nat.zero_le v)]
    omega

/-! ### The sums -/

/-- The summand `(-1)^(|t|-1) ∏_{s ∈ t} w(gap_t(s))` of the identity. -/
def cyclicTerm (Q : ℝ) (m : ℕ) (t : Finset ℕ) : ℝ :=
  (-1) ^ (t.card - 1) * ∏ s ∈ t, gapWeight Q (cyclicGap m t s)

/-- The sum over the subsets `t ∋ 0` of `{0, …, m-1}`, weighted by the wrap-around gap
`m - max t`. -/
def rootedSum (Q : ℝ) (m : ℕ) : ℝ :=
  ∑ t ∈ (range m).powerset.filter (0 ∈ ·), ((m - t.sup id : ℕ) : ℝ) * cyclicTerm Q m t

theorem rootedSum_zero (Q : ℝ) : rootedSum Q 0 = 0 := by
  simp [rootedSum]

theorem cyclicTerm_image_add (Q : ℝ) {m : ℕ} {t : Finset ℕ} (a : ℕ)
    (ht : ∀ s ∈ t, s + a < m) : cyclicTerm Q m (t.image (· + a)) = cyclicTerm Q m t := by
  unfold cyclicTerm
  rw [card_image_of_injective _ (add_left_injective a),
    prod_image (add_left_injective a).injOn]
  congr 1
  exact prod_congr rfl fun s hs => by rw [cyclicGap_image_add a ht hs]

theorem le_sup_id {t : Finset ℕ} {s : ℕ} (hs : s ∈ t) : s ≤ t.sup id :=
  le_sup (f := id) hs

/-- Translation by the least element: the sum over all nonempty subsets is the rooted sum. -/
theorem sum_nonempty_eq_rootedSum (Q : ℝ) (m : ℕ) :
    ∑ t ∈ (range m).powerset.filter Finset.Nonempty, cyclicTerm Q m t = rootedSum Q m := by
  unfold rootedSum
  have hconst : ∀ t ∈ (range m).powerset.filter (0 ∈ ·),
      ((m - t.sup id : ℕ) : ℝ) * cyclicTerm Q m t =
        ∑ _a ∈ range (m - t.sup id), cyclicTerm Q m t := by
    intro t _
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [sum_congr rfl hconst, sum_sigma']
  symm
  refine sum_nbij' (fun x => x.1.image (· + x.2))
    (fun t => ⟨t.image (· - sInf (t : Set ℕ)), sInf (t : Set ℕ)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t₀, a⟩ hx
    obtain ⟨ht₀, ha⟩ := mem_sigma.mp hx
    obtain ⟨-, h0⟩ := mem_filter.mp ht₀
    have ha' := mem_range.mp ha
    refine mem_filter.mpr ⟨mem_powerset.mpr fun v hv => ?_, ⟨0 + a, mem_image_of_mem _ h0⟩⟩
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    have := le_sup_id hw
    exact mem_range.mpr (by omega)
  · intro t ht
    obtain ⟨htm, hne⟩ := mem_filter.mp ht
    have htm' := mem_powerset.mp htm
    have hμ : sInf (t : Set ℕ) ∈ t := Nat.sInf_mem (s := (t : Set ℕ)) hne
    have hμle : ∀ s ∈ t, sInf (t : Set ℕ) ≤ s := fun s hs => Nat.sInf_le hs
    have hμm := mem_range.mp (htm' hμ)
    have himg : ∀ v ∈ t.image (· - sInf (t : Set ℕ)), v + sInf (t : Set ℕ) < m := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      have := hμle w hw
      have := mem_range.mp (htm' hw)
      omega
    have hsup : (t.image (· - sInf (t : Set ℕ))).sup id + sInf (t : Set ℕ) < m := by
      obtain ⟨v, hv, hveq⟩ := exists_mem_eq_sup (t.image (· - sInf (t : Set ℕ)))
        (hne.image (fun x : ℕ => x - sInf (t : Set ℕ))) id
      rw [hveq]
      exact himg v hv
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fun v hv => ?_, ?_⟩, ?_⟩
    · have := himg v hv
      exact mem_range.mpr (by omega)
    · exact mem_image.mpr ⟨_, hμ, Nat.sub_self _⟩
    · dsimp only
      exact mem_range.mpr (by omega)
  · rintro ⟨t₀, a⟩ hx
    obtain ⟨ht₀, -⟩ := mem_sigma.mp hx
    obtain ⟨-, h0⟩ := mem_filter.mp ht₀
    have hamem : a ∈ t₀.image (· + a) := mem_image.mpr ⟨0, h0, zero_add a⟩
    have hinf : sInf ((t₀.image (· + a) : Finset ℕ) : Set ℕ) = a := by
      refine le_antisymm (Nat.sInf_le hamem) (le_csInf ⟨a, hamem⟩ fun v hv => ?_)
      obtain ⟨w, -, rfl⟩ := mem_image.mp hv
      omega
    simp only
    rw [hinf, image_image]
    have : ((· - a) ∘ (· + a)) = id := by
      funext x
      simp
    rw [this, image_id]
  · intro t ht
    obtain ⟨-, hne⟩ := mem_filter.mp ht
    have hμle : ∀ s ∈ t, sInf (t : Set ℕ) ≤ s := fun s hs => Nat.sInf_le hs
    simp only
    rw [image_image]
    ext v
    simp only [mem_image, Function.comp]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Nat.sub_add_cancel (hμle w hw)]
      exact hw
    · intro hv
      exact ⟨v, hv, Nat.sub_add_cancel (hμle v hv)⟩
  · rintro ⟨t₀, a⟩ hx
    obtain ⟨ht₀, ha⟩ := mem_sigma.mp hx
    have ha' := mem_range.mp ha
    dsimp only at ha' ⊢
    refine (cyclicTerm_image_add Q a fun s hs => ?_).symm
    have := le_sup_id hs
    omega

theorem sup_insert_zero_image {g : ℕ} {t : Finset ℕ} (hne : t.Nonempty) :
    (insert 0 (t.image (g + ·))).sup id = g + t.sup id := by
  refine le_antisymm (Finset.sup_le fun v hv => ?_) ?_
  · rcases mem_insert.mp hv with rfl | hv
    · exact Nat.zero_le _
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      have := le_sup_id hw
      simp only [id]
      omega
  · obtain ⟨v, hv, hveq⟩ := exists_mem_eq_sup t hne id
    rw [hveq]
    exact le_sup_id (mem_insert_of_mem (mem_image_of_mem _ hv))

/-- Splitting off the first gap: for `m ≥ 1`, `R(m) + ∑_{g=1}^{m-1} w(g) R(m - g) = m w(m)`. -/
theorem rootedSum_rec (Q : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    rootedSum Q m + ∑ g ∈ Ico 1 m, gapWeight Q g * rootedSum Q (m - g) =
      m * gapWeight Q m := by
  have h0mem : ({0} : Finset ℕ) ∈ (range m).powerset.filter (0 ∈ ·) :=
    mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (mem_range.mpr hm)),
      mem_singleton_self 0⟩
  have hsingle : ((m - ({0} : Finset ℕ).sup id : ℕ) : ℝ) * cyclicTerm Q m {0} =
      m * gapWeight Q m := by
    have hgap : cyclicGap m {0} 0 = m := by
      rw [cyclicGap_eq_of_max (singleton_subset_iff.mpr (mem_range.mpr hm))
        (mem_singleton_self 0) (mem_singleton_self 0) (fun v hv => by simp_all)
        (fun v _ => Nat.zero_le v)]
      omega
    simp [cyclicTerm, hgap]
  -- the remaining subsets, indexed by their first gap
  have hsplit : ∑ x ∈ (Ico 1 m).sigma (fun g => (range (m - g)).powerset.filter (0 ∈ ·)),
      -(gapWeight Q x.1 * (((m - x.1 - x.2.sup id : ℕ) : ℝ) * cyclicTerm Q (m - x.1) x.2)) =
      ∑ t ∈ ((range m).powerset.filter (0 ∈ ·)).erase {0},
        ((m - t.sup id : ℕ) : ℝ) * cyclicTerm Q m t := by
    refine sum_nbij' (fun x => insert 0 (x.2.image (x.1 + ·)))
      (fun t => ⟨cyclicGap m t 0, (t.erase 0).image (· - cyclicGap m t 0)⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨g, t⟩ hx
      obtain ⟨hg, ht⟩ := mem_sigma.mp hx
      dsimp only at hg ht
      obtain ⟨hg1, hgm⟩ := mem_Ico.mp hg
      obtain ⟨ht', h0⟩ := mem_filter.mp ht
      refine mem_erase.mpr ⟨fun h => ?_, mem_filter.mpr ⟨mem_powerset.mpr
        (insert_zero_image_subset hgm.le hg1 (mem_powerset.mp ht')), mem_insert_self _ _⟩⟩
      have : g + 0 ∈ insert 0 (t.image (g + ·)) := mem_insert_of_mem (mem_image_of_mem _ h0)
      rw [h, mem_singleton] at this
      omega
    · intro t ht
      obtain ⟨hne0, ht'⟩ := mem_erase.mp ht
      obtain ⟨htm, h0⟩ := mem_filter.mp ht'
      have htm' := mem_powerset.mp htm
      have hpos : ∃ v ∈ t, 0 < v := by
        by_contra hcon
        push Not at hcon
        apply hne0
        ext v
        simp only [mem_singleton]
        exact ⟨fun hv => Nat.le_zero.mp (hcon v hv), fun hv => hv ▸ h0⟩
      obtain ⟨u, hu, hu0, hnext⟩ := exists_next hpos
      have hgap : cyclicGap m t 0 = u := by
        rw [cyclicGap_eq_of_next htm' hu hu0 hnext]
        omega
      have hum := mem_range.mp (htm' hu)
      rw [hgap]
      refine mem_sigma.mpr ⟨mem_Ico.mpr ⟨hu0, hum⟩, mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩⟩
      · intro v hv
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
        obtain ⟨hw0, hw⟩ := mem_erase.mp hw
        have := hnext w hw (Nat.pos_of_ne_zero hw0)
        have := mem_range.mp (htm' hw)
        dsimp only
        exact mem_range.mpr (by omega)
      · exact mem_image.mpr ⟨u, mem_erase.mpr ⟨by omega, hu⟩, Nat.sub_self u⟩
    · rintro ⟨g, t⟩ hx
      obtain ⟨hg, ht⟩ := mem_sigma.mp hx
      dsimp only at hg ht
      obtain ⟨hg1, hgm⟩ := mem_Ico.mp hg
      obtain ⟨ht', h0⟩ := mem_filter.mp ht
      simp only
      rw [cyclicGap_insert_zero_zero hgm.le hg1 (mem_powerset.mp ht') h0,
        erase_insert (zero_notMem_image_add hg1 t), image_image]
      have : ((· - g) ∘ (g + ·)) = id := by
        funext x
        simp
      rw [this, image_id]
    · intro t ht
      obtain ⟨hne0, ht'⟩ := mem_erase.mp ht
      obtain ⟨htm, h0⟩ := mem_filter.mp ht'
      have htm' := mem_powerset.mp htm
      have hpos : ∃ v ∈ t, 0 < v := by
        by_contra hcon
        push Not at hcon
        apply hne0
        ext v
        simp only [mem_singleton]
        exact ⟨fun hv => Nat.le_zero.mp (hcon v hv), fun hv => hv ▸ h0⟩
      obtain ⟨u, hu, hu0, hnext⟩ := exists_next hpos
      have hgap : cyclicGap m t 0 = u := by
        rw [cyclicGap_eq_of_next htm' hu hu0 hnext]
        omega
      simp only
      rw [hgap, image_image]
      ext v
      simp only [mem_insert, mem_image, mem_erase, Function.comp]
      constructor
      · rintro (rfl | ⟨w, ⟨hw0, hw⟩, rfl⟩)
        · exact h0
        · have := hnext w hw (Nat.pos_of_ne_zero hw0)
          rw [Nat.add_sub_cancel' this]
          exact hw
      · intro hv
        by_cases hv0 : v = 0
        · exact Or.inl hv0
        · have := hnext v hv (Nat.pos_of_ne_zero hv0)
          exact Or.inr ⟨v, ⟨hv0, hv⟩, Nat.add_sub_cancel' this⟩
    · rintro ⟨g, t⟩ hx
      obtain ⟨hg, ht⟩ := mem_sigma.mp hx
      dsimp only at hg ht
      obtain ⟨hg1, hgm⟩ := mem_Ico.mp hg
      obtain ⟨ht', h0⟩ := mem_filter.mp ht
      have htm := mem_powerset.mp ht'
      have hne : t.Nonempty := ⟨0, h0⟩
      have hcard : 1 ≤ t.card := card_pos.mpr hne
      simp only
      rw [sup_insert_zero_image hne]
      unfold cyclicTerm
      rw [card_insert_of_notMem (zero_notMem_image_add hg1 t),
        card_image_of_injective _ (add_right_injective g),
        prod_insert (zero_notMem_image_add hg1 t),
        prod_image (add_right_injective g).injOn,
        cyclicGap_insert_zero_zero hgm.le hg1 htm h0,
        prod_congr rfl fun s hs =>
          congrArg (gapWeight Q) (cyclicGap_insert_zero_add hgm.le hg1 htm h0 hs),
        show m - (g + t.sup id) = m - g - t.sup id by omega,
        show t.card + 1 - 1 = (t.card - 1) + 1 by omega, pow_succ]
      ring
  have hR : ∑ g ∈ Ico 1 m, gapWeight Q g * rootedSum Q (m - g) =
      ∑ x ∈ (Ico 1 m).sigma (fun g => (range (m - g)).powerset.filter (0 ∈ ·)),
        gapWeight Q x.1 * (((m - x.1 - x.2.sup id : ℕ) : ℝ) * cyclicTerm Q (m - x.1) x.2) := by
    simp_rw [rootedSum, mul_sum]
    rw [sum_sigma']
  have hR0 : rootedSum Q m = ∑ t ∈ ((range m).powerset.filter (0 ∈ ·)).erase {0},
      ((m - t.sup id : ℕ) : ℝ) * cyclicTerm Q m t + m * gapWeight Q m := by
    unfold rootedSum
    rw [← sum_erase_add _ _ h0mem, hsingle]
  rw [hR0, hR, ← hsplit, sum_neg_distrib]
  ring

end CyclicGapIdentity

/-! ### The identity -/

open CyclicGapIdentity in
/-- **An alternating sum over the subsets of a cycle.** For `m > 0` and a real `Q > 1`, the sum
over the nonempty subsets `t` of `{0, …, m-1}` of `(-1)^{|t|-1} ∏_{s ∈ t} [gap_t(s)]⁻¹` is
`(-1)^{m-1} / (Q^m - 1)`, where `[g] = ∏_{k=1}^{g} (Q^k - 1)`. -/
theorem cyclicGapIdentity : CyclicGapIdentityStatement := by
  intro m hm Q hQ
  have hrec : ∀ n, ∑ g ∈ range (n + 1), gapWeight Q g * rootedSum Q (n - g) =
      n * gapWeight Q n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [rootedSum_zero]
    · rw [sum_range_succ, Nat.sub_self, rootedSum_zero, mul_zero, add_zero,
        sum_range_eq_add_Ico _ hn, gapWeight_zero, one_mul, Nat.sub_zero, rootedSum_rec Q hn]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have := eq_of_convolution hQ (rootedSum Q) (rootedSum_zero Q) hrec k
  rw [← sum_nonempty_eq_rootedSum] at this
  rw [Nat.add_sub_cancel]
  exact this

end Langlands.Combinatorics
