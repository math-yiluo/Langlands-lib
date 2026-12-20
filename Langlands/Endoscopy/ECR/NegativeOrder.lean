import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Tactic.Linarith

/-! # Moving a leading segment and ordering a string of nested segments -/

namespace Langlands.Endoscopy.ECR.NegativePacking

/-- The real endpoints of a segment and the test for its cuspidal label to
be the distinguished one. The unitary label is fixed before taking twists. -/
structure Line (Δ : Type*) where
  same : Δ → Prop
  lo : Δ → ℝ
  hi : Δ → ℝ

namespace Line
variable {Δ : Type*} (L : Line Δ)

/-- Twice the midpoint, used to order standard modules. -/
def weight (a : Δ) := L.lo a + L.hi a

def Ordered (t : List Δ) : Prop := t.Pairwise fun a b => L.weight b ≤ L.weight a

/-- A segment on the chosen line may cross a segment of another label or
one with which it is nested. -/
def CanSwap (a b : Δ) : Prop := L.same a ∧ (L.same b →
  (L.lo a ≤ L.lo b ∧ L.hi b ≤ L.hi a) ∨ (L.lo b ≤ L.lo a ∧ L.hi a ≤ L.hi b))

/-- Invariance of a property of ordered factors under a single permitted swap. -/
def Exchanges (P : List Δ → Prop) : Prop := ∀ a b, L.CanSwap a b → ∀ u v : List Δ,
    P (u ++ a :: b :: v) ↔ P (u ++ b :: a :: v)

variable {L} {P : List Δ → Prop}

private theorem cross {a b : Δ} (ha : L.same a) (h : L.lo b ≤ L.lo a)
    (hw : L.weight a ≤ L.weight b) : L.CanSwap a b := by
  unfold weight at hw
  exact ⟨ha, fun _ => Or.inr ⟨h, by linarith⟩⟩

private theorem pull (H : L.Exchanges P) {a : Δ} {l r : List Δ}
    (hc : ∀ b ∈ l, L.CanSwap a b) (u : List Δ) (hp : P (u ++ (l ++ a :: r))) :
    P (u ++ a :: (l ++ r)) := by
  induction l generalizing u with
  | nil => exact hp
  | cons b l ih =>
    apply (H a b (hc b (by simp)) u (l ++ r)).mpr
    simpa using ih (fun d hd => hc d (List.mem_cons_of_mem _ hd)) (u ++ [b]) (by simpa using hp)

/-- Among segments of the chosen label a maximal lower endpoint can be
brought to the front. Only the original order by midpoint is used. -/
theorem first (H : L.Exchanges P) {t : List Δ} (ht : L.Ordered t) (hp : P t)
    {a : Δ} (ha : a ∈ t) (hs : L.same a) :
    ∃ b r, L.same b ∧ L.lo a ≤ L.lo b ∧ P (b :: r) := by
  classical
  let f := t.toFinset.filter L.same
  obtain ⟨b, hb, hm⟩ := f.exists_max_image L.lo ⟨a, Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr ha, hs⟩⟩
  obtain ⟨hb, hsb⟩ := Finset.mem_filter.mp hb
  obtain ⟨l, r, he⟩ := List.append_of_mem (List.mem_toFinset.mp hb)
  refine ⟨b, l ++ r, hsb, hm a (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, hs⟩), ?_⟩
  rw [he] at hp
  have hw := (List.pairwise_append.mp (show L.Ordered (l ++ b :: r) by rwa [← he])).2.2
  refine pull H (a := b) (l := l) (r := r) ?_ [] hp
  intro d hd
  refine ⟨hsb, fun hsd => ?_⟩
  have hd' : d ∈ t := he.symm ▸ List.mem_append_left _ hd
  have hle := hm d (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd', hsd⟩)
  exact (cross hsb hle (hw d hd b (by simp))).2 hsd

private theorem insert (H : L.Exchanges P) {a : Δ} {t : List Δ} (ht : L.Ordered t)
    (hc : ∀ b ∈ t, L.weight a < L.weight b → L.CanSwap a b)
    (u : List Δ) (hp : P (u ++ a :: t)) :
    ∃ s : List Δ, (s : Multiset Δ) = ↑(a :: t) ∧ L.Ordered s ∧ P (u ++ s) := by
  induction t generalizing u with
  | nil => exact ⟨[a], rfl, by simp [Ordered], hp⟩
  | cons b t ih =>
    obtain ⟨hb,ht⟩ := List.pairwise_cons.mp ht
    by_cases h : L.weight b ≤ L.weight a
    · refine ⟨a :: b :: t, rfl, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hb,ht⟩⟩, hp⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact h
      · exact le_trans (hb d hd) h
    · have hp' := (H a b (hc b (by simp) (lt_of_not_ge h)) u t).mp hp
      obtain ⟨s, he, hs, hps⟩ := ih ht (fun d hd => hc d (List.mem_cons_of_mem _ hd))
        (u ++ [b]) (by simpa using hp')
      refine ⟨b :: s, ?_, List.pairwise_cons.mpr ⟨?_, hs⟩, by simpa using hps⟩
      · rw [← Multiset.cons_coe, he, ← Multiset.cons_coe, ← Multiset.cons_coe, ← Multiset.cons_coe,
          Multiset.cons_swap]
      · intro d hd
        have : d ∈ a :: t := Multiset.mem_coe.mp (he ▸ Multiset.mem_coe.mpr hd)
        rcases List.mem_cons.mp this with rfl | hd'
        · exact le_of_lt (lt_of_not_ge h)
        · exact hb d hd'

/-- Insert the new segments into the ordered residual list. Every inverted
pair involving a new segment can be exchanged by containment or by label. -/
theorem order (H : L.Exchanges P) {x : ℝ} {w t : List Δ} (ht : L.Ordered t)
    (hw : ∀ a ∈ w, L.same a ∧ L.lo a = x) (hold : ∀ b ∈ t, L.same b → L.lo b < x)
    (u : List Δ) (hp : P (u ++ (w ++ t))) :
    ∃ s : List Δ, (s : Multiset Δ) = ↑(w ++ t) ∧ L.Ordered s ∧ P (u ++ s) := by
  induction w generalizing u with
  | nil => exact ⟨t, rfl, ht, hp⟩
  | cons a w ih =>
    obtain ⟨ha, hax⟩ := hw a (by simp)
    obtain ⟨s, he, hs, hps⟩ := ih (fun d hd => hw d (List.mem_cons_of_mem _ hd))
      (u ++ [a]) (by simpa using hp)
    have hc (b) (hb : b ∈ s) (h : L.weight a < L.weight b) : L.CanSwap a b := by
      refine ⟨ha, fun hsb => ?_⟩
      have hb' : b ∈ w ++ t := Multiset.mem_coe.mp (he ▸ Multiset.mem_coe.mpr hb)
      have hle : L.lo b ≤ L.lo a := by
        rw [hax]
        rcases List.mem_append.mp hb' with h' | h'
        · exact le_of_eq (hw b (List.mem_cons_of_mem _ h')).2
        · exact (hold b h' hsb).le
      exact (cross ha hle h.le).2 hsb
    obtain ⟨v,hv,hord,hpv⟩ := insert H hs hc u (by simpa using hps)
    exact ⟨v, by rw [hv, ← Multiset.cons_coe, he]; rfl, hord, hpv⟩

end Line
end Langlands.Endoscopy.ECR.NegativePacking
