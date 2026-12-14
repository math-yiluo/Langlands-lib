import Langlands.Representation.RealReductive.ZuckermanKoszulMatching
import Mathlib.SetTheory.Cardinal.Finite

/-! # Exactness estimates on homogeneous Koszul levels -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman.KoszulIndex

open Module

variable {I K J T : Type*} [DecidableEq I] [DecidableEq K] [LinearOrder T]
  (s : T ↪ I) (p : T ↪ K) (P : KoszulIndex I K J → Prop)
  (hp : ∀ x y, Step s p x y → (P x ↔ P y))

/-- The allowed indices of a fixed exterior degree. The predicate can impose
an equation between the polynomial and exterior weights. -/
abbrev Level (P : KoszulIndex I K J → Prop) (n : ℕ) :=
  {x : KoszulIndex I K J // P x ∧ x.slots.card = n}

include hp in
theorem exists_step_out {n : ℕ} (x : Level P n) (ho : Outgoing s p x.val) :
    ∃ y : Level P (n + 1), Incoming s p y.val ∧ Step s p x.val y.val := by
  obtain ⟨a, ha, hn⟩ := ho
  let y : KoszulIndex I K J := ⟨insert (s a) x.val.slots,
    x.val.powers + Pi.single (p a) 1, x.val.label⟩
  have he : Step s p x.val y := ⟨a, hn, rfl, rfl, rfl⟩
  refine ⟨⟨y, (hp _ _ he).mp x.property.1, (Finset.card_insert_of_notMem hn).trans
    (congrArg (· + 1) x.property.2)⟩, ⟨a, ?_, Finset.mem_insert_self .., ?_⟩, he⟩
  · intro b hb
    exact ⟨Finset.mem_insert_of_mem (ha b hb).1, by
      simp [y, (ha b hb).2, Pi.single_eq_of_ne (p.injective.ne hb.ne)]⟩
  · simp [y]

include hp in
theorem exists_step_in {n : ℕ} (y : Level P (n + 1)) (hi : Incoming s p y.val) :
    ∃ x : Level P n, Outgoing s p x.val ∧ Step s p x.val y.val := by
  obtain ⟨a, ha, hm, hn⟩ := hi
  let x : KoszulIndex I K J := ⟨y.val.slots.erase (s a),
    y.val.powers - Pi.single (p a) 1, y.val.label⟩
  have he : Step s p x y.val := by
    refine ⟨a, Finset.notMem_erase _ _, (Finset.insert_erase hm).symm, ?_, rfl⟩
    funext k
    by_cases h : k = p a
    · subst k
      simp [x, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    · simp [x, Pi.single_eq_of_ne h]
  refine ⟨⟨x, (hp _ _ he).mpr y.property.1, ?_⟩, ⟨a, ?_, Finset.notMem_erase _ _⟩, he⟩
  · simp only [x, Finset.card_erase_of_mem hm, y.property.2, Nat.add_sub_cancel]
  · intro b hb
    exact ⟨Finset.mem_erase.mpr ⟨s.injective.ne hb.ne, (ha b hb).1⟩,
      by simp [x, (ha b hb).2]⟩

/-- The two counts controlled by the rank of the differential from level `n`. -/
def Bounds (n r : ℕ) : Prop :=
  Nat.card {x : Level P n // Outgoing s p x.val} ≤ r ∧
  Nat.card {y : Level P (n + 1) // Incoming s p y.val} ≤ r

include hp in
/-- The leading terms give two lower bounds for the same rank. -/
theorem bounds_of_leading [Fintype K] {n : ℕ} [Finite (Level P n)] [Finite (Level P (n + 1))]
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (D : U →ₗ[ℂ] V)
    (v : Level P n → U) (w : Level P (n + 1) → Module.Dual ℂ V)
    (h : ∀ (x : Level P n) (y : Level P (n + 1)), x.val.degree < y.val.degree →
      (w y (D (v x)) ≠ 0 ↔ Step s p x.val y.val)) :
    Bounds s p P n (finrank ℂ (LinearMap.range D)) := by
  classical
  constructor
  · let A := {x : Level P n // Outgoing s p x.val}
    let := Fintype.ofFinite A
    choose y hy he using fun a : A => exists_step_out s p P hp a.val a.property
    rw [Nat.card_eq_fintype_card]
    refine koszul_rank_bound s p D (fun a : A => a.val.val) (fun a => (y a).val)
      (fun a => v a.val) (fun a => w (y a)) (Or.inl ?_) (fun a => a.property) hy he ?_ ?_
    · exact fun _ _ hxy => Subtype.ext (Subtype.ext hxy)
    · intro a
      exact (h _ _ (by rw [degree_step s p (he a)]; exact Nat.lt_succ_self _)).mpr (he a)
    · exact fun _ _ hd => (h _ _ hd).mp
  · let A := {y : Level P (n + 1) // Incoming s p y.val}
    let := Fintype.ofFinite A
    choose x hx he using fun a : A => exists_step_in s p P hp a.val a.property
    rw [Nat.card_eq_fintype_card]
    refine koszul_rank_bound s p D (fun a : A => (x a).val) (fun a => a.val.val)
      (fun a => v (x a)) (fun a => w a.val) (Or.inr ?_) hx (fun a => a.property) he ?_ ?_
    · exact fun _ _ hxy => Subtype.ext (Subtype.ext hxy)
    · intro a
      exact (h _ _ (by rw [degree_step s p (he a)]; exact Nat.lt_succ_self _)).mpr (he a)
    · exact fun _ _ hd => (h _ _ hd).mp

omit [DecidableEq I] [DecidableEq K] in
/-- Below the number of directions, the two adjacent rank estimates account for
the whole level. This includes level zero, with no preceding differential. -/
theorem card_level_le [Fintype T] {n a b : ℕ} [Finite (Level P n)]
    (hn : n < Fintype.card T) (ha : ∀ m, n = m + 1 → Bounds s p P m a)
    (hb : Bounds s p P n b) : Nat.card (Level P n) ≤ a + b := by
  classical
  let O (x : Level P n) := Outgoing s p x.val
  let H (x : Level P n) := Incoming s p x.val
  have hi : Nat.card {x : Level P n // H x} ≤ a := by
    unfold H
    cases n with
    | zero =>
      have : IsEmpty {x : Level P 0 // Incoming s p x.val} := by
        constructor
        rintro ⟨x, k, _, hm, _⟩
        exact (Finset.card_pos.mpr ⟨s k, hm⟩).ne' x.property.2
      simp
    | succ m => exact (ha m rfl).2
  have ho : Nat.card {x : Level P n // O x} ≤ b := hb.1
  let := Fintype.ofFinite (Level P n)
  simp only [Nat.card_eq_fintype_card] at hi ho ⊢
  have hle : Fintype.card {x : Level P n // ¬ O x} ≤ Fintype.card {x : Level P n // H x} :=
    Fintype.card_subtype_mono _ _ fun x => incoming_of_not_outgoing s p (by rw [x.property.2]; exact hn)
  rw [Fintype.card_subtype_compl] at hle
  omega

end Langlands.RealReductive.Zuckerman.KoszulIndex
