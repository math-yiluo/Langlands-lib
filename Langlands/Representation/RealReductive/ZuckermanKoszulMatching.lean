import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # A rank bound from matching Koszul terms -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Module

/-- An exterior monomial, polynomial exponents, and a coefficient label. -/
@[ext] structure KoszulIndex (I K J : Type*) where
  slots : Finset I
  powers : K → ℕ
  label : J

namespace KoszulIndex

variable {I K J T : Type*} [DecidableEq I] [DecidableEq K] [LinearOrder T]
  (s : T ↪ I) (p : T ↪ K)

/-- Total polynomial degree. -/
def degree [Fintype K] (x : KoszulIndex I K J) : ℕ := ∑ k, x.powers k

/-- A nonzero Koszul term inserts a slot and raises the corresponding exponent. -/
def Step (x y : KoszulIndex I K J) : Prop :=
  ∃ a : T, s a ∉ x.slots ∧ y.slots = insert (s a) x.slots ∧
    y.powers = x.powers + Pi.single (p a) 1 ∧ y.label = x.label

/-- Earlier directions are all present with zero exponent. -/
def Before (x : KoszulIndex I K J) (a : T) : Prop :=
  ∀ b < a, s b ∈ x.slots ∧ x.powers (p b) = 0

/-- The first available direction has an empty exterior slot. -/
def Outgoing (x : KoszulIndex I K J) : Prop :=
  ∃ a, Before s p x a ∧ s a ∉ x.slots

/-- The first available direction has an occupied slot and positive exponent. -/
def Incoming (x : KoszulIndex I K J) : Prop :=
  ∃ a, Before s p x a ∧ s a ∈ x.slots ∧ x.powers (p a) ≠ 0

omit [DecidableEq I] [DecidableEq K] in
theorem not_outgoing_of_incoming {x : KoszulIndex I K J} (h : Incoming s p x) :
    ¬ Outgoing s p x := by
  obtain ⟨a, ha, hmem, hpos⟩ := h
  rintro ⟨b, hb, hn⟩
  rcases lt_trichotomy a b with h | rfl | h
  · exact hpos (hb _ h).2
  · exact hn hmem
  · exact hn (ha _ h).1

omit [DecidableEq I] [DecidableEq K] in
theorem incoming_of_not_outgoing [Fintype T] {x : KoszulIndex I K J}
    (hcard : x.slots.card < Fintype.card T) (h : ¬ Outgoing s p x) : Incoming s p x := by
  classical
  let S := Finset.univ.filter fun a => ¬ (s a ∈ x.slots ∧ x.powers (p a) = 0)
  have hs : S.Nonempty := by
    by_contra hn
    have hall (a : T) : s a ∈ x.slots := by
      by_contra hna
      exact hn ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => hna he.1⟩⟩
    have hsub : Finset.univ.map s ⊆ x.slots := by
      intro i hi
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
      exact hall a
    exact hcard.not_ge (by simpa using Finset.card_le_card hsub)
  let a := S.min' hs
  have ha : Before s p x a := by
    intro b hb
    by_contra hn
    exact hb.not_ge (Finset.min'_le S b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
  have hm : s a ∈ x.slots := Classical.byContradiction fun hn => h ⟨a, ha, hn⟩
  exact ⟨a, ha, hm, fun hz => (Finset.mem_filter.mp (S.min'_mem hs)).2 ⟨hm, hz⟩⟩

private theorem step_direction {x y : KoszulIndex I K J} {a b c : T}
    (ha : Before s p x a) (hn : s a ∉ x.slots)
    (hb : Before s p y b) (hm : s b ∈ y.slots) (hz : y.powers (p b) ≠ 0)
    (hc : s c ∉ x.slots) (he : y.slots = insert (s c) x.slots)
    (hf : y.powers = x.powers + Pi.single (p c) 1) : a = c ∧ b = c := by
  have hac : a ≤ c := le_of_not_gt fun h => hc (ha _ h).1
  have hbc : b ≤ c := by
    apply le_of_not_gt
    intro h
    have hh := (hb c h).2
    simp [hf] at hh
  rcases lt_trichotomy a b with h | rfl | h
  · have hh := (hb a h).1
    rw [he, Finset.mem_insert] at hh
    exact ((h.trans_le hbc).ne (s.injective (hh.resolve_right hn))).elim
  · rw [he, Finset.mem_insert] at hm
    exact ⟨s.injective (hm.resolve_right hn), s.injective (hm.resolve_right hn)⟩
  · exact (hz (by simp [hf, (ha b h).2, Pi.single_eq_of_ne
      (p.injective.ne (h.trans_le hac).ne)])).elim

theorem unique_target {x y z : KoszulIndex I K J} (hx : Outgoing s p x)
    (hy : Incoming s p y) (hz : Incoming s p z) (h : Step s p x y) (g : Step s p x z) :
    y = z := by
  obtain ⟨a, ha, hn⟩ := hx
  obtain ⟨b, hb, hm, ht⟩ := hy
  obtain ⟨b', hb', hm', ht'⟩ := hz
  obtain ⟨c, hc, he, hf, hl⟩ := h
  obtain ⟨c', hc', he', hf', hl'⟩ := g
  obtain ⟨rfl, _⟩ := step_direction s p ha hn hb hm ht hc he hf
  obtain ⟨rfl, _⟩ := step_direction s p ha hn hb' hm' ht' hc' he' hf'
  exact KoszulIndex.ext (he.trans he'.symm) (hf.trans hf'.symm) (hl.trans hl'.symm)

theorem unique_source {x y z : KoszulIndex I K J} (hx : Outgoing s p x)
    (hy : Outgoing s p y) (hz : Incoming s p z) (h : Step s p x z) (g : Step s p y z) :
    x = y := by
  obtain ⟨a, ha, hn⟩ := hx
  obtain ⟨a', ha', hn'⟩ := hy
  obtain ⟨b, hb, hm, ht⟩ := hz
  obtain ⟨c, hc, he, hf, hl⟩ := h
  obtain ⟨c', hc', he', hf', hl'⟩ := g
  have heq₀ := (step_direction s p ha hn hb hm ht hc he hf).2
  have heq := heq₀.symm.trans (step_direction s p ha' hn' hb hm ht hc' he' hf').2
  subst c'
  refine KoszulIndex.ext ?_ (add_right_cancel (hf.symm.trans hf')) (hl.symm.trans hl')
  simpa only [Finset.erase_insert hc, Finset.erase_insert hc'] using
    congrArg (fun S : Finset I => S.erase (s c)) (he.symm.trans he')

variable [Fintype K]

omit [LinearOrder T] in
theorem degree_step {x y : KoszulIndex I K J} (h : Step s p x y) :
    y.degree = x.degree + 1 := by
  obtain ⟨a, _, _, hpow, _⟩ := h
  simp [degree, hpow, Finset.sum_add_distrib, Pi.single_apply]

end KoszulIndex

open KoszulIndex

variable {U V A : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

private theorem independent_by_degree (v : A → V) (w : A → Module.Dual ℂ V) (g : A → ℕ)
    (hne : ∀ a, w a (v a) ≠ 0)
    (hoff : ∀ a b, g a ≤ g b → w b (v a) ≠ 0 → a = b) : LinearIndependent ℂ v := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro t f hf i hi
  by_contra hn
  let S := t.filter (fun a => f a ≠ 0)
  obtain ⟨b, hb, hmax⟩ := S.exists_max_image g ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
  obtain ⟨hbt, hfb⟩ := Finset.mem_filter.mp hb
  have hw := congrArg (w b) hf
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem b hbt] at hw
  · rw [map_smul, smul_eq_mul] at hw
    exact mul_ne_zero hfb (hne b) hw
  · intro a ha hab
    by_cases hz : f a = 0
    · simp [hz]
    have he : w b (v a) = 0 := Classical.byContradiction fun h =>
      hab (hoff a b (hmax a (Finset.mem_filter.mpr ⟨ha, hz⟩)) h)
    rw [map_smul, he, smul_zero]

/-- A family of matched leading terms bounds the rank of a linear map from below.
Terms of lower polynomial degree are unrestricted. Either endpoint may be used
to index the matched pairs. -/
theorem koszul_rank_bound [FiniteDimensional ℂ V] [Fintype A]
    {I K J T : Type*} [DecidableEq I] [DecidableEq K] [Fintype K] [LinearOrder T]
    (s : T ↪ I) (p : T ↪ K) (D : U →ₗ[ℂ] V)
    (x y : A → KoszulIndex I K J) (v : A → U) (w : A → Module.Dual ℂ V)
    (hinj : Function.Injective x ∨ Function.Injective y)
    (ho : ∀ a, Outgoing s p (x a)) (hi : ∀ a, Incoming s p (y a))
    (hs : ∀ a, Step s p (x a) (y a)) (hn : ∀ a, w a (D (v a)) ≠ 0)
    (hl : ∀ a b, (x a).degree < (y b).degree → w b (D (v a)) ≠ 0 → Step s p (x a) (y b)) :
    Fintype.card A ≤ finrank ℂ (LinearMap.range D) := by
  have h : LinearIndependent ℂ (fun a => D.rangeRestrict (v a)) := by
    refine independent_by_degree _ (fun b => (w b).comp (LinearMap.range D).subtype)
      (fun a => (x a).degree) hn ?_
    intro a b hab hba
    have he := hl a b (by rw [degree_step s p (hs b)]; exact Nat.lt_succ_of_le hab) hba
    rcases hinj with h | h
    · exact h (unique_source s p (ho a) (ho b) (hi b) he (hs b))
    · exact h (unique_target s p (ho a) (hi a) (hi b) (hs a) he)
  exact h.fintype_card_le_finrank

end Langlands.RealReductive.Zuckerman
