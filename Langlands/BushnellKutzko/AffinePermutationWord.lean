import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic

/-! # Ascending words for affine permutations of `ℤ` -/

namespace Langlands.BushnellKutzko.AffinePerm

/-- The group of affine permutations of `ℤ` of period `e`: the permutations `u` with
`u (t + e) = u t + e`. -/
def affinePerm (e : ℕ) : Subgroup (Equiv.Perm ℤ) where
  carrier := {u | ∀ t : ℤ, u (t + e) = u t + e}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro u v (hu : ∀ t : ℤ, u (t + e) = u t + e) (hv : ∀ t : ℤ, v (t + e) = v t + e) t
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hv, hu]
  inv_mem' := by
    intro u (hu : ∀ t : ℤ, u (t + e) = u t + e) t
    apply u.injective
    rw [hu]
    simp

theorem mem_affinePerm {e : ℕ} {u : Equiv.Perm ℤ} :
    u ∈ affinePerm e ↔ ∀ t : ℤ, u (t + e) = u t + e := Iff.rfl

theorem apply_add_mul {e : ℕ} {u : Equiv.Perm ℤ} (hu : u ∈ affinePerm e) (t q : ℤ) :
    u (t + e * q) = u t + e * q := by
  have hnat : ∀ (n : ℕ) (s : ℤ), u (s + e * n) = u s + e * n := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [show s + (e : ℤ) * ((n + 1 : ℕ) : ℤ) = (s + e * n) + e by push_cast; ring,
        mem_affinePerm.1 hu, ih]
      push_cast; ring
  obtain ⟨n, rfl | rfl⟩ := q.eq_nat_or_neg
  · exact hnat n t
  · have h := hnat n (t + e * (-(n : ℤ)))
    rw [show t + (e : ℤ) * (-(n : ℤ)) + e * n = t by ring] at h
    linarith

theorem addRight_mem (e : ℕ) (a : ℤ) : Equiv.addRight a ∈ affinePerm e := by
  intro t
  simp only [Equiv.coe_addRight]
  ring

/-- The function exchanging `t` and `t + 1` for every `t ≡ i (mod e)`; the identity when
`e < 2`. -/
def swapFun (e : ℕ) (i t : ℤ) : ℤ :=
  if 2 ≤ e then
    if (e : ℤ) ∣ t - i then t + 1 else if (e : ℤ) ∣ t - (i + 1) then t - 1 else t
  else t

theorem not_dvd_one {e : ℕ} (he : 2 ≤ e) : ¬ (e : ℤ) ∣ 1 := by
  intro h
  have := Int.le_of_dvd one_pos h
  omega

theorem swapFun_of_dvd {e : ℕ} (he : 2 ≤ e) {i t : ℤ} (h : (e : ℤ) ∣ t - i) :
    swapFun e i t = t + 1 := by
  unfold swapFun
  rw [ite_eq_left he, ite_eq_left h]

theorem swapFun_of_dvd_succ {e : ℕ} (he : 2 ≤ e) {i t : ℤ} (h : (e : ℤ) ∣ t - (i + 1)) :
    swapFun e i t = t - 1 := by
  have h' : ¬ (e : ℤ) ∣ t - i := by
    intro h2
    apply not_dvd_one he
    have := Int.dvd_sub h2 h
    rwa [show t - i - (t - (i + 1)) = 1 by ring] at this
  unfold swapFun
  rw [ite_eq_left he, ite_eq_right h', ite_eq_left h]

theorem swapFun_of_not {e : ℕ} {i t : ℤ} (h1 : ¬ (e : ℤ) ∣ t - i)
    (h2 : ¬ (e : ℤ) ∣ t - (i + 1)) : swapFun e i t = t := by
  unfold swapFun
  split_ifs <;> rfl

theorem swapFun_involutive (e : ℕ) (i : ℤ) : Function.Involutive (swapFun e i) := by
  intro t
  by_cases he : 2 ≤ e
  · by_cases h1 : (e : ℤ) ∣ t - i
    · rw [swapFun_of_dvd he h1, swapFun_of_dvd_succ he]
      · ring
      · rwa [show t + 1 - (i + 1) = t - i by ring]
    · by_cases h2 : (e : ℤ) ∣ t - (i + 1)
      · rw [swapFun_of_dvd_succ he h2, swapFun_of_dvd he]
        · ring
        · rwa [show t - 1 - i = t - (i + 1) by ring]
      · rw [swapFun_of_not h1 h2, swapFun_of_not h1 h2]
  · unfold swapFun
    rw [ite_eq_right he, ite_eq_right he]

/-- The affine permutation exchanging `t` and `t + 1` for every `t ≡ i (mod e)`; the identity
when `e < 2`. -/
def adjSwap (e : ℕ) (i : ℤ) : Equiv.Perm ℤ := (swapFun_involutive e i).toPerm

@[simp] theorem adjSwap_apply (e : ℕ) (i t : ℤ) : adjSwap e i t = swapFun e i t := rfl

theorem adjSwap_mul_self (e : ℕ) (i : ℤ) : adjSwap e i * adjSwap e i = 1 := by
  ext t
  simp only [Equiv.Perm.mul_apply, adjSwap_apply, Equiv.Perm.one_apply]
  exact swapFun_involutive e i t

theorem adjSwap_mem (e : ℕ) (i : ℤ) : adjSwap e i ∈ affinePerm e := by
  intro t
  simp only [adjSwap_apply]
  by_cases he : 2 ≤ e
  · by_cases h1 : (e : ℤ) ∣ t - i
    · have h1' : (e : ℤ) ∣ t + e - i := by
        rw [show t + (e : ℤ) - i = (t - i) + e by ring]; exact dvd_add_self_right.mpr h1
      rw [swapFun_of_dvd he h1, swapFun_of_dvd he h1']; ring
    · have h1' : ¬ (e : ℤ) ∣ t + e - i := by
        rw [show t + (e : ℤ) - i = (t - i) + e by ring]; exact fun h => h1 (dvd_add_self_right.mp h)
      by_cases h2 : (e : ℤ) ∣ t - (i + 1)
      · have h2' : (e : ℤ) ∣ t + e - (i + 1) := by
          rw [show t + (e : ℤ) - (i + 1) = (t - (i + 1)) + e by ring]
          exact dvd_add_self_right.mpr h2
        rw [swapFun_of_dvd_succ he h2, swapFun_of_dvd_succ he h2']; ring
      · have h2' : ¬ (e : ℤ) ∣ t + e - (i + 1) := by
          rw [show t + (e : ℤ) - (i + 1) = (t - (i + 1)) + e by ring]
          exact fun h => h2 (dvd_add_self_right.mp h)
        rw [swapFun_of_not h1 h2, swapFun_of_not h1' h2']
  · unfold swapFun
    rw [ite_eq_right he, ite_eq_right he]

theorem adjSwap_self {e : ℕ} (he : 2 ≤ e) (i : ℤ) : adjSwap e i i = i + 1 := by
  rw [adjSwap_apply, swapFun_of_dvd he (by simp)]

theorem adjSwap_succ {e : ℕ} (he : 2 ≤ e) (i : ℤ) : adjSwap e i (i + 1) = i := by
  rw [adjSwap_apply, swapFun_of_dvd_succ he (by simp)]; ring

theorem adjSwap_of_lt {e : ℕ} {i t : ℤ} (h1 : i + 1 < t) (h2 : t < i + e) :
    adjSwap e i t = t := by
  rw [adjSwap_apply]
  apply swapFun_of_not
  · intro h
    have := Int.le_of_dvd (by omega) h
    omega
  · intro h
    have := Int.le_of_dvd (by omega) h
    omega

/-- The energy `∑_{0 ≤ t < e} (u t - t)^2` of an affine permutation. -/
def energy (e : ℕ) (u : Equiv.Perm ℤ) : ℤ := ∑ t ∈ Finset.range e, (u (t : ℤ) - t) ^ 2

theorem energy_nonneg (e : ℕ) (u : Equiv.Perm ℤ) : 0 ≤ energy e u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_Ico_eq_sum_range {e : ℕ} (he : 0 < e) (g : ℕ → ℤ) (hg : ∀ t, g (t + e) = g t)
    (n : ℕ) : ∑ t ∈ Finset.Ico n (n + e), g t = ∑ t ∈ Finset.range e, g t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, Finset.sum_eq_sum_Ico_succ_bot (by omega : n < n + e),
      show n + 1 + e = (n + e) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : n + 1 ≤ n + e), hg]
    ring

theorem energy_eq_sum_Ico {e : ℕ} (he : 0 < e) {u : Equiv.Perm ℤ} (hu : u ∈ affinePerm e)
    (n : ℕ) : energy e u = ∑ t ∈ Finset.Ico n (n + e), (u (t : ℤ) - t) ^ 2 := by
  rw [energy, sum_Ico_eq_sum_range he (fun t : ℕ => (u (t : ℤ) - t) ^ 2)]
  intro t
  have := mem_affinePerm.1 hu t
  push_cast
  rw [this]
  ring

theorem energy_mul_adjSwap_lt {e : ℕ} (he : 2 ≤ e) {u : Equiv.Perm ℤ} (hu : u ∈ affinePerm e)
    (i : ℕ) (h : u ((i : ℤ) + 1) < u i) : energy e (u * adjSwap e i) < energy e u := by
  have he0 : 0 < e := by omega
  rw [energy_eq_sum_Ico he0 (mul_mem hu (adjSwap_mem e i)) i, energy_eq_sum_Ico he0 hu i,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : i < i + e),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : i + 1 < i + e),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : i < i + e),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : i + 1 < i + e)]
  have htail : ∑ t ∈ Finset.Ico (i + 1 + 1) (i + e), ((u * adjSwap e i) (t : ℤ) - t) ^ 2 =
      ∑ t ∈ Finset.Ico (i + 1 + 1) (i + e), (u (t : ℤ) - t) ^ 2 := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_Ico] at ht
    rw [Equiv.Perm.mul_apply, adjSwap_of_lt (by omega) (by omega)]
  rw [htail, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, adjSwap_self he]
  push_cast
  rw [adjSwap_succ he]
  nlinarith [h]

/-- **Ascending words.** Every affine permutation `u` of period `e > 0` is a translation
followed by a product of the adjacent exchanges `adjSwap e i`, `0 ≤ i < e`, such that every
prefix `v` of the word ascends at the next exchange: `v i < v (i + 1)`. The word is empty
unless `2 ≤ e`. -/
theorem exists_ascending_word {e : ℕ} (he : 0 < e) {u : Equiv.Perm ℤ} (hu : u ∈ affinePerm e) :
    ∃ (a : ℤ) (l : List (Fin e)),
      u = Equiv.addRight a * (l.map fun i : Fin e => adjSwap e ((i : ℕ) : ℤ)).prod ∧
      (l = [] ∨ 2 ≤ e) ∧
      ∀ (j : ℕ) (hj : j < l.length),
        (Equiv.addRight a * ((l.take j).map fun i : Fin e => adjSwap e ((i : ℕ) : ℤ)).prod)
            ((l[j] : ℕ) : ℤ) <
          (Equiv.addRight a * ((l.take j).map fun i : Fin e => adjSwap e ((i : ℕ) : ℤ)).prod)
            (((l[j] : ℕ) : ℤ) + 1) := by
  induction' hn : (energy e u).toNat using Nat.strong_induction_on with n ih generalizing u
  by_cases hd : ∃ i : Fin e, u (((i : ℕ) : ℤ) + 1) < u ((i : ℕ) : ℤ)
  · obtain ⟨i, hi⟩ := hd
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      subst he1
      have := mem_affinePerm.1 hu ((i : ℕ) : ℤ)
      push_cast at this
      omega
    have hlt := energy_mul_adjSwap_lt he2 hu i hi
    have hnn := energy_nonneg e (u * adjSwap e ((i : ℕ) : ℤ))
    obtain ⟨a, l, hul, -, hasc⟩ := ih (energy e (u * adjSwap e ((i : ℕ) : ℤ))).toNat (by omega)
      (mul_mem hu (adjSwap_mem e _)) rfl
    refine ⟨a, l ++ [i], ?_, Or.inr he2, ?_⟩
    · rw [List.map_append, List.prod_append, ← mul_assoc, ← hul]
      simp [mul_assoc, adjSwap_mul_self]
    · intro j hj
      rw [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · rw [List.take_append_of_le_length hj'.le]
        simp only [List.getElem_append_left hj']
        exact hasc j hj'
      · rw [List.take_append_of_le_length le_rfl, List.take_length, ← hul]
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
          Equiv.Perm.mul_apply, adjSwap_self he2, adjSwap_succ he2]
        exact hi
  · simp only [not_exists, not_lt] at hd
    have hstep : ∀ t : ℤ, u t < u (t + 1) := by
      intro t
      have hr0 : 0 ≤ t % (e : ℤ) := Int.emod_nonneg _ (by omega)
      have hr1 : t % (e : ℤ) < e := Int.emod_lt_of_pos _ (by omega)
      have hdec : t = ((t % (e : ℤ)).toNat : ℤ) + e * (t / e) := by
        rw [Int.toNat_of_nonneg hr0]; exact (Int.emod_add_mul_ediv t e).symm
      have hlt : (t % (e : ℤ)).toNat < e := by omega
      have h1 := hd ⟨(t % (e : ℤ)).toNat, hlt⟩
      have hne : u (((t % (e : ℤ)).toNat : ℤ) + 1) ≠ u ((t % (e : ℤ)).toNat : ℤ) := by
        intro h
        have := u.injective h
        omega
      have h2 : u ((t % (e : ℤ)).toNat : ℤ) < u (((t % (e : ℤ)).toNat : ℤ) + 1) :=
        lt_of_le_of_ne h1 (Ne.symm hne)
      have e1 := apply_add_mul hu ((t % (e : ℤ)).toNat : ℤ) (t / e)
      have e2 := apply_add_mul hu (((t % (e : ℤ)).toNat : ℤ) + 1) (t / e)
      rw [← hdec] at e1
      rw [show ((t % (e : ℤ)).toNat : ℤ) + 1 + e * (t / e) = t + 1 by omega] at e2
      rw [e1, e2]
      omega
    have hmono : StrictMono u := strictMono_int_of_lt_succ hstep
    have hsucc : ∀ t : ℤ, u (t + 1) = u t + 1 := by
      intro t
      obtain ⟨s, hs⟩ := u.surjective (u t + 1)
      have hts : t < s := by
        by_contra hle
        have := hmono.monotone (not_lt.mp hle)
        omega
      have := hmono.monotone (show t + 1 ≤ s by omega)
      have := hstep t
      omega
    have hper : Function.Periodic (fun t : ℤ => u t - t) 1 := by
      intro t
      simp only
      rw [hsucc]
      ring
    refine ⟨u 0, [], ?_, Or.inl rfl, ?_⟩
    · ext t
      have h0 : u t - t = u 0 - 0 := by simpa using hper.int_mul_eq t
      simp only [List.map_nil, List.prod_nil, mul_one, Equiv.coe_addRight]
      omega
    · intro j hj
      simp at hj

/-- An adjacent exchange preserves the order of `a < b`, except for the pairs `(t, t + 1)` with
`t ≡ i (mod e)` that it exchanges. -/
theorem adjSwap_lt_of_lt {e : ℕ} (he : 2 ≤ e) {i a b : ℤ} (hab : a < b)
    (hne : ¬ ((e : ℤ) ∣ a - i ∧ b = a + 1)) : adjSwap e i a < adjSwap e i b := by
  have h1 := not_dvd_one he
  simp only [adjSwap_apply]
  by_cases hA : (e : ℤ) ∣ a - i
  · rw [swapFun_of_dvd he hA]
    have hb1 : b ≠ a + 1 := fun h => hne ⟨hA, h⟩
    by_cases hB : (e : ℤ) ∣ b - i
    · rw [swapFun_of_dvd he hB]; omega
    · by_cases hB' : (e : ℤ) ∣ b - (i + 1)
      · rw [swapFun_of_dvd_succ he hB']
        have hd : (e : ℤ) ∣ b - a - 1 := by
          have := Int.dvd_sub hB' hA
          rwa [show b - (i + 1) - (a - i) = b - a - 1 by ring] at this
        have := Int.le_of_dvd (by omega) hd
        omega
      · rw [swapFun_of_not hB hB']; omega
  · by_cases hA' : (e : ℤ) ∣ a - (i + 1)
    · rw [swapFun_of_dvd_succ he hA']
      by_cases hB : (e : ℤ) ∣ b - i
      · rw [swapFun_of_dvd he hB]; omega
      · by_cases hB' : (e : ℤ) ∣ b - (i + 1)
        · rw [swapFun_of_dvd_succ he hB']; omega
        · rw [swapFun_of_not hB hB']; omega
    · rw [swapFun_of_not hA hA']
      by_cases hB : (e : ℤ) ∣ b - i
      · rw [swapFun_of_dvd he hB]; omega
      · by_cases hB' : (e : ℤ) ∣ b - (i + 1)
        · rw [swapFun_of_dvd_succ he hB']
          have hb1 : b ≠ a + 1 := by
            intro h
            apply hA
            rwa [show a - i = b - (i + 1) by rw [h]; ring]
          omega
        · rw [swapFun_of_not hB hB']; exact hab

/-- For `2 ≤ e`, an affine permutation of period `e` that maps every ray `[t, ∞)` with
`t ≢ i + 1 (mod e)` onto itself (`t ≤ u s ↔ t ≤ s` for all `s`) is the identity or the adjacent
exchange at `i`. -/
theorem eq_one_or_eq_adjSwap_of_rays {e : ℕ} (he : 2 ≤ e) {u : Equiv.Perm ℤ}
    (hu : u ∈ affinePerm e) (i : ℤ)
    (hray : ∀ t s : ℤ, ¬ (e : ℤ) ∣ t - (i + 1) → (t ≤ u s ↔ t ≤ s)) :
    u = 1 ∨ u = adjSwap e i := by
  have h1 := not_dvd_one he
  have hfix : ∀ s : ℤ, ¬ (e : ℤ) ∣ s - i → ¬ (e : ℤ) ∣ s - (i + 1) → u s = s := by
    intro s hs hs'
    have a1 := (hray s s hs').mpr le_rfl
    have a2 := hray (s + 1) s (by rwa [show s + 1 - (i + 1) = s - i by ring])
    omega
  have hlow : ∀ s : ℤ, (e : ℤ) ∣ s - i → (u s = s ∨ u s = s + 1) ∧ (u (s + 1) = s ∨ u (s + 1) = s + 1) := by
    intro s hs
    have n1 : ¬ (e : ℤ) ∣ s - (i + 1) := by
      intro h
      apply h1
      have := Int.dvd_sub hs h
      rwa [show s - i - (s - (i + 1)) = 1 by ring] at this
    have n2 : ¬ (e : ℤ) ∣ s + 2 - (i + 1) := by
      intro h
      apply h1
      have := Int.dvd_sub h hs
      rwa [show s + 2 - (i + 1) - (s - i) = 1 by ring] at this
    have a1 := (hray s s n1).mpr le_rfl
    have a2 := hray (s + 2) s n2
    have a3 := (hray s (s + 1) n1).mpr (by omega)
    have a4 := hray (s + 2) (s + 1) n2
    constructor <;> omega
  have hper : ∀ s : ℤ, (e : ℤ) ∣ s - i → u s = u i + (s - i) ∧ u (s + 1) = u (i + 1) + (s - i) := by
    intro s ⟨q, hq⟩
    have e1 := apply_add_mul hu i q
    have e2 := apply_add_mul hu (i + 1) q
    rw [← hq] at e1 e2
    rw [show i + (s - i) = s by ring] at e1
    rw [show i + 1 + (s - i) = s + 1 by ring] at e2
    exact ⟨e1, e2⟩
  have hi := hlow i (by simp)
  have hinj : u i ≠ u (i + 1) := fun h => by
    have := u.injective h
    omega
  rcases hi.1 with h0 | h0
  · left
    have h0' : u (i + 1) = i + 1 := by omega
    ext s
    simp only [Equiv.Perm.one_apply]
    by_cases hs : (e : ℤ) ∣ s - i
    · rw [(hper s hs).1, h0]; ring
    · by_cases hs' : (e : ℤ) ∣ s - (i + 1)
      · have := (hper (s - 1) (by rwa [show s - 1 - i = s - (i + 1) by ring])).2
        rw [show s - 1 + 1 = s by ring] at this
        rw [this, h0']; ring
      · exact hfix s hs hs'
  · right
    have h0' : u (i + 1) = i := by omega
    ext s
    simp only [adjSwap_apply]
    by_cases hs : (e : ℤ) ∣ s - i
    · rw [swapFun_of_dvd he hs, (hper s hs).1, h0]; ring
    · by_cases hs' : (e : ℤ) ∣ s - (i + 1)
      · have := (hper (s - 1) (by rwa [show s - 1 - i = s - (i + 1) by ring])).2
        rw [show s - 1 + 1 = s by ring] at this
        rw [swapFun_of_dvd_succ he hs', this, h0']; ring
      · rw [swapFun_of_not hs hs']; exact hfix s hs hs'

/-- The translation by `a` as an element of the group of affine permutations. -/
def shift (e : ℕ) (a : ℤ) : affinePerm e := ⟨Equiv.addRight a, addRight_mem e a⟩

/-- The adjacent exchange at `i` as an element of the group of affine permutations. -/
def swap (e : ℕ) (i : ℤ) : affinePerm e := ⟨adjSwap e i, adjSwap_mem e i⟩

theorem swap_mul_self (e : ℕ) (i : ℤ) : swap e i * swap e i = 1 :=
  Subtype.ext (adjSwap_mul_self e i)

/-- The affine permutation `shift e a * swap e l₀ * ⋯ * swap e l_{k-1}` for
`l = [l₀, …, l_{k-1}]`. -/
def word (e : ℕ) (a : ℤ) (l : List (Fin e)) : affinePerm e :=
  shift e a * (l.map fun i : Fin e => swap e ((i : ℕ) : ℤ)).prod

theorem coe_word (e : ℕ) (a : ℤ) (l : List (Fin e)) :
    ((word e a l : affinePerm e) : Equiv.Perm ℤ) =
      Equiv.addRight a * (l.map fun i : Fin e => adjSwap e ((i : ℕ) : ℤ)).prod := by
  rw [word, Subgroup.coe_mul, Subgroup.val_list_prod, List.map_map]
  rfl

theorem word_take_succ (e : ℕ) (a : ℤ) (l : List (Fin e)) {j : ℕ} (hj : j < l.length) :
    word e a (l.take (j + 1)) = word e a (l.take j) * swap e ((l[j] : ℕ) : ℤ) := by
  rw [word, word, List.take_succ_eq_append_getElem hj, List.map_append, List.prod_append,
    mul_assoc]
  simp

/-- **Ascending words**, in the group of affine permutations. -/
theorem exists_word {e : ℕ} (he : 0 < e) (u : affinePerm e) :
    ∃ (a : ℤ) (l : List (Fin e)), u = word e a l ∧ (l = [] ∨ 2 ≤ e) ∧
      ∀ (j : ℕ) (hj : j < l.length),
        ((word e a (l.take j) : affinePerm e) : Equiv.Perm ℤ) ((l[j] : ℕ) : ℤ) <
          ((word e a (l.take j) : affinePerm e) : Equiv.Perm ℤ) (((l[j] : ℕ) : ℤ) + 1) := by
  obtain ⟨a, l, hul, hl, hasc⟩ := exists_ascending_word he u.2
  refine ⟨a, l, Subtype.ext (by rw [coe_word]; exact hul), hl, ?_⟩
  intro j hj
  rw [coe_word]
  exact hasc j hj

end Langlands.BushnellKutzko.AffinePerm
