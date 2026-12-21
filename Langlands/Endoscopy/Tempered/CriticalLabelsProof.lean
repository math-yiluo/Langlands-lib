import Langlands.Endoscopy.Tempered.CriticalLabelsStatement
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

/-! # Obtaining the critical labels from the multiplicity pattern -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization MokComponents

universe j
variable {ι : Type j} [Fintype ι]

private theorem initial_segment (p : ι → Prop) [DecidablePred p] {q r : ℕ}
    (hq : Fintype.card {i // p i} = q) (hr : Fintype.card ι = r) :
    q ≤ r ∧ ∃ tag : Fin r ≃ ι, ∀ k, p (tag k) ↔ k.val < q := by
  let m := Fintype.card {i // ¬ p i}
  let e : Fin q ⊕ Fin m ≃ ι :=
    (Equiv.sumCongr (Fintype.equivFinOfCardEq hq).symm
      (Fintype.equivFin {i // ¬ p i}).symm).trans (Equiv.sumCompl p)
  have hc : q + m = r := by
    simpa only [Fintype.card_sum, Fintype.card_fin, hr] using Fintype.card_congr e
  rw [← hc]
  refine ⟨Nat.le_add_right _ _, finSumFinEquiv.symm.trans e, ?_⟩
  intro k
  obtain ⟨a | a, rfl⟩ := (finSumFinEquiv (m := q) (n := m)).surjective k
  · rw [Equiv.trans_apply, Equiv.symm_apply_apply, finSumFinEquiv_apply_left]
    exact iff_of_true ((Fintype.equivFinOfCardEq hq).symm a).property a.isLt
  · rw [Equiv.trans_apply, Equiv.symm_apply_apply, finSumFinEquiv_apply_right]
    exact iff_of_false ((Fintype.equivFin {i // ¬ p i}).symm a).property
      (Nat.not_lt.mpr (Nat.le_add_right _ _))

private theorem first_index (i : ι) {r : ℕ} (hr : Fintype.card ι = r) :
    ∃ h : 1 ≤ r, ∃ tag : Fin r ≃ ι, tag ⟨0, h⟩ = i := by
  have h : 0 < r := hr ▸ Fintype.card_pos_iff.mpr ⟨i⟩
  let e := (Fintype.equivFinOfCardEq hr).symm
  refine ⟨h, e.trans (Equiv.swap (e ⟨0, h⟩) i), ?_⟩
  exact Equiv.swap_apply_left _ _

omit [Fintype ι] in
private theorem odd_bit (B : Signs ι) {i : ι} (hg : B.good i)
    (hm : B.mult i = 1 ∨ B.mult i = 3) : B.Active i ∧ B.z i = 1 := by
  have ha : B.Active i := ⟨hg, by omega⟩
  refine ⟨ha, ?_⟩
  rw [Signs.z, ite_eq_left ha]
  rcases hm with h | h <;> rw [h] <;> decide

theorem criticalLabels : CriticalLabelsStatement.{j} := by
  intro ι _ B r hr
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨i, hi⟩, hall⟩ q hq
    have hpos : 0 < q := hq ▸ Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
    obtain ⟨hle, tag, htag⟩ := initial_segment (fun i => B.mult i = 2) hq hr
    have ha (k : ι) : B.Active k := ⟨(hall k).1, by have := (hall k).2; omega⟩
    refine ⟨hpos, hle, tag, ?_, fun hs => ⟨hs, tag.injective,
      fun k => iff_of_true (ha k) (tag.surjective k), ?_⟩⟩
    · intro l
      constructor
      · intro hl
        obtain ⟨k, rfl⟩ := tag.surjective l
        exact ⟨k, rfl, (htag k).mp hl⟩
      · rintro ⟨k, rfl, hk⟩
        exact (htag k).mpr hk
    · intro k
      by_cases hk : k.val < q
      · rw [Signs.z, ite_eq_left (ha _), (htag k).mpr hk, odd1, ite_eq_right (by simp [not_le.mpr hk])]
        decide
      · have hm := (hall (tag k)).2.resolve_right (mt (htag k).mp hk)
        rw [odd1, ite_eq_left (by simp [le_of_not_gt hk])]
        exact (odd_bit B (hall _).1 (.inl hm)).2
  · rintro ⟨i, hi, hm, hrest⟩
    obtain ⟨h, tag, h0⟩ := first_index i hr
    subst i
    refine ⟨h, tag, hi, hm, hrest, fun hs => ⟨hs, tag.injective.comp Subtype.val_injective, ?_, ?_⟩⟩
    · intro l
      constructor
      · intro hl
        obtain ⟨k, rfl⟩ := tag.surjective l
        refine ⟨⟨k, ?_⟩, rfl⟩
        intro hk
        exact hi ((Fin.ext hk : k = ⟨0, h⟩) ▸ hl.1)
      · rintro ⟨k, rfl⟩
        have hj := hrest (tag k.val) (fun he => k.property (congrArg Fin.val (tag.injective he)))
        exact (odd_bit B hj.1 (.inl hj.2)).1
    · intro k
      have hj := hrest (tag k.val) (fun he => k.property (congrArg Fin.val (tag.injective he)))
      exact (odd_bit B hj.1 (.inl hj.2)).2
  · rintro ⟨i, hi, hm, hrest⟩
    have hall (l : ι) : B.Active l ∧ B.z l = 1 := by
      by_cases hl : l = i
      · subst l
        exact odd_bit B hi (.inr hm)
      · exact odd_bit B (hrest l hl).1 (.inl (hrest l hl).2)
    obtain ⟨h, tag, h0⟩ := first_index i hr
    subst i
    exact ⟨h, tag, hi, hm, hrest, fun hs => ⟨hs, tag.injective,
      fun l => iff_of_true (hall l).1 (tag.surjective l), fun k => (hall (tag k)).2⟩⟩

end Langlands.Endoscopy.Tempered
