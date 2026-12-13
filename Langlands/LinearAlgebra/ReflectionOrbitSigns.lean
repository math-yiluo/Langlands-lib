import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

/-! # Stabilizers detected by normalized reflection coordinates -/

set_option autoImplicit false
noncomputable section

namespace Langlands

variable {W : Type*} [Group W]

/-- The normalized values `f t w` of reflecting forms at points `w x`
relative to a regular point `x`. The generating reflections are indexed
by the subset `S` of the group. -/
structure ReflectionOrbitSigns (S : Set W) (f : W → W → ℝ) : Prop where
  generate : Subgroup.closure S = ⊤
  square : ∀ t ∈ S, t * t = 1
  stable : ∀ s ∈ S, ∀ t ∈ S, s * t * s ∈ S
  unit : ∀ t ∈ S, f t 1 = 1
  diag : ∀ t ∈ S, f t t = -1
  reflect : ∀ t ∈ S, ∀ s ∈ S, ∀ w, f t (s * w) = f t w + (f t s - 1) * f s w
  conjugate : ∀ t ∈ S, ∀ s ∈ S, ∀ w, f (s * t * s) w * f t s = f t (s * w)
  separate : Set.InjOn f S

namespace ReflectionOrbitSigns
variable {S : Set W} {f : W → W → ℝ} (H : ReflectionOrbitSigns S f)
  {s t : W}

private def Simple (S : Set W) (f : W → W → ℝ) (s : W) : Prop :=
  s ∈ S ∧ ∀ t ∈ S, t ≠ s → 0 < f t s

include H

private theorem reciprocal (ht : t ∈ S) (hs : s ∈ S) :
    f (s * t * s) s * f t s = 1 := by
  rw [H.conjugate t ht s hs, H.square s hs, H.unit t ht]

private theorem delete (L : List W) (hL : ∀ s ∈ L, Simple S f s)
    (ht : t ∈ S) (h : f t L.prod < 0) :
    ∃ M : List W, (∀ s ∈ M, Simple S f s) ∧ M.length + 1 = L.length ∧ M.prod = t * L.prod := by
  induction L generalizing t with
  | nil => simp [H.unit t ht] at h; linarith
  | cons s L ih =>
    have hs := hL s (by simp)
    have hh := fun u hu => hL u (List.mem_cons_of_mem s hu)
    by_cases he : t = s
    · subst t
      exact ⟨L, hh, rfl, by rw [List.prod_cons, ← mul_assoc, H.square s hs.1, one_mul]⟩
    rw [List.prod_cons, ← H.conjugate t ht s hs.1] at h
    obtain ⟨M, hM, hm, hp⟩ := ih hh (H.stable s hs.1 t ht)
      (neg_of_mul_neg_left h (hs.2 t ht he).le)
    refine ⟨s :: M, ?_, by simp [hm], ?_⟩
    · simpa using And.intro hs hM
    · rw [List.prod_cons, hp, List.prod_cons, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        H.square s hs.1, one_mul, mul_assoc]

variable [Fintype W]

omit H in
private def energy (f : W → W → ℝ) (s : W) := ∑ w, f s w ^ 2

private theorem pos (ht : t ∈ S) : 0 < energy f t := by
  exact Finset.sum_pos' (fun w _ => sq_nonneg _) ⟨1, Finset.mem_univ _, by simp [H.unit t ht]⟩

private theorem mixed (ht : t ∈ S) (hs : s ∈ S) :
    (1 - f t s) * energy f s = 2 * ∑ w, f t w * f s w := by
  have he := Equiv.sum_comp (Equiv.mulLeft s) (fun w => f t w * f s w)
  change ∑ w, f t (s * w) * f s (s * w) = _ at he
  rw [energy, Finset.mul_sum, Finset.mul_sum]
  have he' : ∑ w, (1 - f t s) * f s w ^ 2 = ∑ w, (f t (s * w) * f s (s * w) + f t w * f s w) := by
    apply Finset.sum_congr rfl
    intro w _
    rw [H.reflect t ht s hs, H.reflect s hs s hs, H.diag s hs]
    ring
  rw [he', Finset.sum_add_distrib, he, ← two_mul, Finset.mul_sum]

private theorem lt_energy (ht : t ∈ S) (hs : s ∈ S) (hne : t ≠ s) (h : f t s ≤ -1) :
    energy f s < energy f t := by
  have hd : 0 < ∑ w, (f t w - f s w) ^ 2 := by
    obtain ⟨w, hw⟩ := Function.ne_iff.mp (mt (H.separate ht hs) hne)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨w, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hw)⟩
  simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hd
  rw [← H.mixed ht hs] at hd
  change 0 < energy f t - _ + energy f s at hd
  nlinarith [H.pos hs]

private theorem conjugate_energy (ht : t ∈ S) (hs : s ∈ S) :
    energy f (s * t * s) * (f t s) ^ 2 = energy f t := by
  rw [energy, Finset.sum_mul]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft s) (fun w => f t w ^ 2))
  apply Finset.sum_congr rfl
  intro w _
  rw [← mul_pow, H.conjugate t ht s hs]
  rfl

private theorem simple_min (ht : t ∈ S) :
    ∃ s, Simple S f s ∧ f s t ≤ -1 := by
  classical
  let A := Finset.univ.filter fun u => u ∈ S
  have ha (u : W) : u ∈ A ↔ u ∈ S := by simp [A]
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image A (fun u => f u t) ⟨t, (ha t).mpr ht⟩
  let B := A.filter fun u => f u t = f m t
  have hb (u : W) : u ∈ B ↔ u ∈ S ∧ f u t = f m t := by simp [B, ha]
  obtain ⟨s, hs', hmax⟩ := Finset.exists_max_image B (energy f) ⟨m, (hb m).mpr ⟨(ha m).mp hm, rfl⟩⟩
  obtain ⟨hs, he⟩ := (hb s).mp hs'
  refine ⟨s, ⟨hs, ?_⟩, he.trans_le ((hmin t ((ha t).mpr ht)).trans_eq (H.diag t ht))⟩
  have low (u : W) (hu : u ∈ S) (hne : u ≠ s) (hneg : f u s < 0) : -1 < f u s := by
    have h₁ := hmin u ((ha u).mpr hu)
    have h₂ := hmin (s * u * s) ((ha _).mpr (H.stable s hs u hu))
    change f m t ≤ f (s * u * s) t at h₂
    have h₃ := H.conjugate u hu s hs t
    rw [H.reflect u hu s hs, he] at h₃
    have hu' : f u t = f m t := by nlinarith [mul_le_mul_of_nonpos_right h₂ hneg.le]
    exact lt_of_not_ge fun h => (H.lt_energy hu hs hne h).not_ge (hmax _ ((hb u).mpr ⟨hu, hu'⟩))
  intro u hu hne
  have hp := H.reciprocal hu hs
  by_contra! h
  have hn : f u s < 0 := lt_of_le_of_ne h (fun he' => by rw [he', mul_zero] at hp; linarith)
  have hn' : f (s * u * s) s < 0 := neg_of_mul_pos_left (by rw [hp]; exact zero_lt_one) h
  have hne' : s * u * s ≠ s := fun he' => hne (mul_left_cancel
    (show s * u = s * s by rw [H.square s hs]; exact mul_right_cancel (by rw [he', one_mul])))
  have hlt := mul_lt_mul_of_neg_right (low _ (H.stable s hs u hu) hne' hn') hn
  linarith [low u hu hne hn]

private theorem generated : Subgroup.closure {s | Simple S f s} = ⊤ := by
  classical
  let K := Subgroup.closure {s | Simple S f s}
  suffices S ⊆ K by
    have h := Subgroup.closure_mono this
    rw [H.generate, Subgroup.closure_eq] at h
    exact top_unique h
  by_contra hn
  obtain ⟨v, hv, hv'⟩ := Set.not_subset.mp hn
  let A := Finset.univ.filter fun t => t ∈ S ∧ t ∉ K
  have ha (t : W) : t ∈ A ↔ t ∈ S ∧ t ∉ K := by simp [A]
  obtain ⟨t, ht', hmax⟩ := Finset.exists_max_image A (energy f) ⟨v, (ha v).mpr ⟨hv, hv'⟩⟩
  obtain ⟨ht, htK⟩ := (ha t).mp ht'
  obtain ⟨s, hs, hst⟩ := H.simple_min ht
  have hsK : s ∈ K := Subgroup.subset_closure hs
  have hne : t ≠ s := fun he => htK (he.symm ▸ hsK)
  have hu := H.stable s hs.1 t ht
  have huK : s * t * s ∉ K := by
    intro h
    apply htK
    have hm := K.mul_mem (K.mul_mem hsK h) hsK
    simpa only [← mul_assoc, H.square s hs.1, one_mul, mul_assoc t s s, mul_one] using hm
  have he := H.lt_energy hs.1 ht hne.symm hst
  have hlt : -1 < f t s := lt_of_not_ge fun h => he.not_ge (H.lt_energy ht hs.1 hne h).le
  have hsymm := H.mixed ht hs.1
  simp_rw [mul_comm (f t _) (f s _)] at hsymm
  rw [← H.mixed hs.1 ht] at hsymm
  have hlt' : f t s < 1 := by
    have hp : 0 < (1 - f s t) * energy f t := mul_pos (by linarith) (H.pos ht)
    rw [← hsymm] at hp
    exact sub_pos.mp (pos_of_mul_pos_left hp (H.pos hs.1).le)
  have hsq : f t s ^ 2 < 1 := by nlinarith
  have hm := mul_lt_of_lt_one_right (H.pos hu) hsq
  rw [H.conjugate_energy ht hs.1] at hm
  exact hm.not_ge (hmax _ ((ha _).mpr ⟨hu, huK⟩))

private theorem words (w : W) : ∃ L : List W, (∀ s ∈ L, Simple S f s) ∧ L.prod = w := by
  have hw : w ∈ Subgroup.closure {s | Simple S f s} := by rw [H.generated]; trivial
  induction hw using Subgroup.closure_induction with
  | mem v hv => exact ⟨[v], by simpa using hv, by simp⟩
  | one => exact ⟨[], by simp, rfl⟩
  | mul u v _ _ hu hv =>
    obtain ⟨L, hL, rfl⟩ := hu
    obtain ⟨M, hM, rfl⟩ := hv
    exact ⟨L ++ M, by intro u hu; exact (List.mem_append.mp hu).elim (hL u) (hM u), List.prod_append⟩
  | inv v hv₀ hv =>
    clear hv₀
    obtain ⟨L, hL, rfl⟩ := hv
    refine ⟨L.reverse, by simpa, ?_⟩
    induction L with
    | nil => simp
    | cons s L ih =>
      have hs := (hL s (by simp)).1
      rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons, mul_inv_rev,
        ih (fun u hu => hL u (List.mem_cons_of_mem _ hu)), inv_eq_of_mul_eq_one_right (H.square s hs)]

/-- Every nonidentity element changes the sign of some reflecting form. -/
theorem eq_one_of_positive (w : W) (hw : ∀ t ∈ S, 0 < f t w) : w = 1 := by
  obtain ⟨L, hL, rfl⟩ := H.words w
  induction L using WellFounded.induction (measure (fun L : List W => L.length)).wf with
  | h L ih =>
    cases L with
    | nil => rfl
    | cons s L =>
      have hs := (hL s (by simp)).1
      have hp := hw s hs
      rw [List.prod_cons, H.reflect s hs s hs, H.diag s hs] at hp
      obtain ⟨M, hM, hm, he⟩ := H.delete L (fun u hu => hL u (List.mem_cons_of_mem _ hu)) hs (by linarith)
      rw [List.prod_cons, ← he] at hw ⊢
      exact ih M (by change M.length < L.length + 1; omega) hM hw

end ReflectionOrbitSigns
end Langlands
