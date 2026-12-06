import Langlands.Group.GL.SingletonBlocks
import Langlands.Representation.Geometric.TypeASolomonCoefficientProof

/-! # The alternating Weyl double-coset count -/

noncomputable section

open Langlands.GeneralLinear Langlands.Geometric Langlands.Geometric.TypeASolomon
open scoped Finset

namespace Langlands.BaseChange

private theorem sourceIncreasing_iff_descents {n : ℕ} (B : BlockShape n) (w : Equiv.Perm (Fin n)) :
    SourceIncreasing B w ↔ permutationDescents w ⊆ B.cuts := by
  have h : SourceIncreasing B w ↔ ∀ i ∈ permutationDescents w, i ∈ B.cuts := by
    simpa only [Equiv.symm_symm] using inverseIncreasing_iff B w.symm
  exact ⟨fun hw _ hi => h.mp hw _ hi, fun hw => h.mpr fun _ hi => hw hi⟩

private theorem singletonCuts (n : ℕ) : (BlockShape.singletons n).cuts = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [BlockShape.cuts_card, BlockShape.singletons_length, Fintype.card_fin]

private theorem descents_revPerm (n : ℕ) :
    permutationDescents (Fin.revPerm : Equiv.Perm (Fin n)) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  rw [mem_descents_iff]
  exact Fin.rev_lt_rev.mpr (lo_lt_hi i)

private theorem descents_eq_univ_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    permutationDescents w = Finset.univ ↔ w = Fin.revPerm := by
  have hrev (v : Equiv.Perm (Fin n)) (hv : permutationDescents v = Finset.univ) :
      v.symm = reversal (BlockShape.singletons n) := by
    apply eq_reversal
    · rw [sourceIncreasing_iff_descents, singletonCuts]
      exact Finset.subset_univ _
    · intro e he
      rw [Equiv.symm_symm, hv] at he
      exact (he (Finset.mem_univ e)).elim
  constructor
  · intro hw
    have h := (hrev w hw).trans (hrev Fin.revPerm (descents_revPerm n)).symm
    simpa only [Equiv.symm_symm] using congrArg (fun v : Equiv.Perm (Fin n) => v.symm) h
  · rintro rfl
    exact descents_revPerm n

private theorem sourceIncreasing_revPerm_iff {n : ℕ} (B : BlockShape n) :
    SourceIncreasing B Fin.revPerm ↔ B = BlockShape.singletons n := by
  rw [sourceIncreasing_iff_descents, descents_revPerm, Finset.univ_subset_iff,
    ← singletonCuts n, BlockShape.cuts_inj]

open Classical in
private theorem signed_cut_sum {n : ℕ} (D : Finset (Fin n)) :
    (∑ S : Finset (Fin n), if D ⊆ S then (-1 : ℤ) ^ Sᶜ.card else 0) =
      if D = Finset.univ then 1 else 0 := by
  by_cases h : D = Finset.univ
  · subst D
    simp only [Finset.univ_subset_iff, ite_true]
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin n))]
    · simp
    · intro S _ hS
      rw [ite_eq_right hS]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_right h]
    obtain ⟨e, he⟩ : ∃ e, e ∉ D := by
      by_contra! hall
      exact h (Finset.eq_univ_of_forall hall)
    have htoggle (S : Finset (Fin n)) : D ⊆ symmDiff S {e} ↔ D ⊆ S := by
      refine forall₂_congr fun i hi => ?_
      have hne : i ≠ e := fun h' => he (h' ▸ hi)
      simp [Finset.mem_symmDiff, hne]
    refine Finset.sum_ninvolution (fun S => symmDiff S {e}) ?_ ?_ ?_ ?_
    · intro S
      by_cases hS : D ⊆ S
      · rw [ite_eq_left hS, ite_eq_left ((htoggle S).mpr hS),
          neg_one_pow_card_compl_symmDiff]
        ring
      · rw [ite_eq_right hS, ite_eq_right (fun hs => hS ((htoggle S).mp hs))]
        ring
    · intro S _ hS
      have hh := congrArg (fun T => e ∈ T) hS
      simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hh
      tauto
    · intro S
      exact Finset.mem_univ _
    · intro S
      exact symmDiff_symmDiff_cancel_right {e} S

open Classical in
private theorem sum_minimal_over_source {n : ℕ} [Fintype (BlockShape n)] (C : BlockShape n)
    (w : Equiv.Perm (Fin n)) :
    (∑ B : BlockShape n, if IsMinimalRepresentative B C w then (-1 : ℤ) ^ (n - B.length) else 0) =
      if SourceIncreasing C w.symm ∧ w = Fin.revPerm then 1 else 0 := by
  by_cases hw : SourceIncreasing C w.symm
  · calc
      _ = ∑ B : BlockShape n,
          if permutationDescents w ⊆ B.cuts then (-1 : ℤ) ^ B.cutsᶜ.card else 0 := by
        apply Finset.sum_congr rfl
        intro B _
        have hmin : IsMinimalRepresentative B C w ↔ permutationDescents w ⊆ B.cuts := by
          change SourceIncreasing B w ∧ SourceIncreasing C w.symm ↔ _
          rw [and_iff_left hw, sourceIncreasing_iff_descents]
        simp only [hmin, B.sign_eq_pow_uncuts_card, BlockShape.uncuts, ← Finset.compl_eq_univ_sdiff]
      _ = ∑ S : Finset (Fin (n - 1)),
          if permutationDescents w ⊆ S then (-1 : ℤ) ^ Sᶜ.card else 0 :=
        Fintype.sum_equiv (BlockShape.cutEquiv n) _ _ (fun _ => rfl)
      _ = _ := by
        rw [signed_cut_sum]
        simp only [descents_eq_univ_iff, hw, true_and]
  · have hnot (B : BlockShape n) : ¬ IsMinimalRepresentative B C w := fun h => hw h.2
    simp [hnot, hw]

open Classical in
/-- The alternating sum of the numbers of minimal Weyl double-coset
representatives is one for the singleton target shape and zero otherwise. -/
def SignedWeylDoubleCosetCountStatement : Prop :=
  ∀ (n : ℕ) (C : BlockShape n),
    letI : Fintype (BlockShape n) := Fintype.ofFinite _
    (∑ B : BlockShape n, (-1 : ℤ) ^ (n - B.length) * (Nat.card (MinimalRepresentatives B C) : ℤ)) =
      if C = BlockShape.singletons n then 1 else 0

open Classical in
/-- Sum over permutations first. For a fixed permutation the optional
cuts cancel in pairs, leaving only the decreasing permutation. -/
theorem signedWeylDoubleCosetCount : SignedWeylDoubleCosetCountStatement := by
  intro n C
  let : Fintype (BlockShape n) := Fintype.ofFinite _
  calc
    _ = ∑ B : BlockShape n, ∑ w : Equiv.Perm (Fin n),
        if IsMinimalRepresentative B C w then (-1 : ℤ) ^ (n - B.length) else 0 := by
      apply Finset.sum_congr rfl
      intro B _
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
    _ = ∑ w : Equiv.Perm (Fin n), ∑ B : BlockShape n,
        if IsMinimalRepresentative B C w then (-1 : ℤ) ^ (n - B.length) else 0 :=
      Finset.sum_comm
    _ = ∑ w : Equiv.Perm (Fin n), if SourceIncreasing C w.symm ∧ w = Fin.revPerm then 1 else 0 :=
      Finset.sum_congr rfl fun w _ => sum_minimal_over_source C w
    _ = _ := by
      rw [Finset.sum_eq_single (Fin.revPerm : Equiv.Perm (Fin n))]
      · simp only [Fin.revPerm_symm, sourceIncreasing_revPerm_iff, and_true]
      · intro w _ hw
        exact ite_eq_right (fun h => hw h.2)
      · intro h
        exact (h (Finset.mem_univ _)).elim

end Langlands.BaseChange
