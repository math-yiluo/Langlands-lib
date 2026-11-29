import Langlands.HarmonicAnalysis.UnitConjugation.CartanScalarContraction
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Int.Interval

/-! # Bounded scalar exponents modulo the center or a noncentral gap -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Finset

universe u v w

variable (F : Type u) [Field F] {A : Type v} [Ring A] [Algebra F A]
  {I : Type w} [Fintype I] {p : I → A} (hp : CompleteOrthogonalIdempotents p)

/-- Either there is a noncentral cut with a prescribed exponent gap, or
the scalar unit has bounded nonnegative exponents modulo the center. -/
def CartanExponentCutoffStatement : Prop :=
  ∀ (π : Fˣ) (n : I → ℤ) (D : ℕ),
    (∃ s : Finset I, (∑ i ∈ s, p i) ∉ Subalgebra.center F A ∧
      ∀ i ∈ s, ∀ j ∉ s, (D : ℤ) < n i - n j) ∨
    ∃ z ∈ Subgroup.center Aˣ, ∃ m : I → ℤ,
      (∀ i, 0 ≤ m i ∧ m i ≤ (Fintype.card I * D : ℕ)) ∧
      idempotentScalarUnits F hp (fun i => π ^ n i) =
        z * idempotentScalarUnits F hp (fun i => π ^ m i)

theorem cartanExponentCutoff : CartanExponentCutoffStatement F hp := by
  classical
  intro π n D
  let S : Finset ℤ := univ.biUnion fun i : I => Ico (n i - D) (n i)
  let cut (a : ℤ) : Finset I := univ.filter fun i => a < n i
  let thresholdsBelow (a : ℤ) : Finset ℤ := S.filter fun b => b < a
  let m (i : I) : ℤ := (thresholdsBelow (n i)).card
  have hcut (a : ℤ) (i : I) : i ∈ cut a ↔ a < n i := by simp [cut]
  have hS : S.card ≤ Fintype.card I * D := calc
    S.card ≤ ∑ i : I, (Ico (n i - D) (n i)).card := card_biUnion_le
    _ = _ := by simp [Int.card_Ico]
  by_cases hGap : ∃ s : Finset I, (∑ i ∈ s, p i) ∉ Subalgebra.center F A ∧
      ∀ i ∈ s, ∀ j ∉ s, (D : ℤ) < n i - n j
  · exact Or.inl hGap
  have hCentral (a : ℤ) (ha : a ∉ S) : (∑ i ∈ cut a, p i) ∈ Subalgebra.center F A := by
    by_contra h
    apply hGap
    refine ⟨cut a, h, fun i hi j hj => ?_⟩
    have hi' : a < n i := (hcut a i).mp hi
    have hj' : n j ≤ a := le_of_not_gt (fun hj' => hj ((hcut a j).mpr hj'))
    by_contra! hle
    apply ha
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_Ico.mpr ⟨by omega, hi'⟩⟩
  have hBetween (x : A) (i j : I) (hij : p i * x * p j ≠ 0) (a : ℤ)
      (ha : (n j ≤ a ∧ a < n i) ∨ (n i ≤ a ∧ a < n j)) : a ∈ S := by
    by_contra h
    apply hij (block_eq_zero_of_central_cut F hp (cut a) (hCentral a h) x ?_)
    simpa only [hcut, not_lt, and_comm] using ha
  have hCount {a b : ℤ} (hab : a ≤ b) (hS' : Ico a b ⊆ S) :
      ((thresholdsBelow b).card : ℤ) - ((thresholdsBelow a).card : ℤ) = b - a := by
    have hsub : thresholdsBelow a ⊆ thresholdsBelow b := by
      intro t ht
      have ⟨htS, hta⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨htS, hta.trans_le hab⟩
    have hDiff : thresholdsBelow b \ thresholdsBelow a = Ico a b := by
      ext t
      simp only [thresholdsBelow, mem_sdiff, mem_filter, mem_Ico]
      constructor
      · rintro ⟨⟨ht, htb⟩, hta⟩
        exact ⟨le_of_not_gt (fun h => hta ⟨ht, h⟩), htb⟩
      · rintro ⟨hta, htb⟩
        exact ⟨⟨hS' (mem_Ico.mpr ⟨hta, htb⟩), htb⟩, fun h => (not_lt_of_ge hta) h.2⟩
    rw [← cast_card_sdiff hsub, hDiff, Int.card_Ico_of_le a b hab]
  have hSame (x : A) (i j : I) (hij : p i * x * p j ≠ 0) : n i - m i = n j - m j := by
    rcases le_total (n i) (n j) with h | h
    · have hc : m j - m i = n j - n i :=
        hCount h fun a ha => hBetween x i j hij a (Or.inr (mem_Ico.mp ha))
      omega
    · have hc : m i - m j = n i - n j :=
        hCount h fun a ha => hBetween x i j hij a (Or.inl (mem_Ico.mp ha))
      omega
  let z := idempotentScalarUnits F hp (fun i => π ^ (n i - m i))
  have hz : z ∈ Subgroup.center Aˣ := by
    apply Subgroup.mem_center_iff.mpr
    intro u
    apply Units.ext
    have h := idempotentScalarUnits_commute_of_corner F hp (fun i => π ^ (n i - m i))
      (u : A) (fun i j hij => congrArg (fun r : ℤ => π ^ r) (hSame (u : A) i j hij))
    exact h.symm
  refine Or.inr ⟨z, hz, m, fun i => ?_, ?_⟩
  · have hcap := (card_le_card (filter_subset (fun b => b < n i) S)).trans hS
    exact ⟨by positivity, Int.ofNat_le.mpr hcap⟩
  · dsimp only [z]
    rw [← map_mul]
    congr 1
    funext i
    change π ^ n i = π ^ (n i - m i) * π ^ m i
    rw [← zpow_add, sub_add_cancel]

end Langlands.HarmonicAnalysis.UnitConjugation
