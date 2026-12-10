import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentReversalRange

/-! # Reversal ranges in the strict strip of segment centers -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

set_option maxHeartbeats 5600000 in
private theorem reversalRange_of_reindexed
    (hSwap : DiscreteSeriesAdjacentReversalRangeTransferFor F S)
    (hI : DiscreteSeriesEndpointPairIrreducibilityFor F S)
    (a : Fˣ) {m : ℕ} (n k : Fin m → ℕ) (δ : ∀ i, Block F (n i + 1)) (x : Fin m → ℂ)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (δ i) y)
    (τ : Equiv.Perm (Fin m))
    (hInv : ∀ p ∈ permutationInversions m τ,
      ¬ SegmentEndpointsSeparated ((x (τ p.1)).re - (k (τ p.1) : ℝ) / 2)
        ((x (τ p.1)).re + (k (τ p.1) : ℝ) / 2) ((x (τ p.2)).re - (k (τ p.2) : ℝ) / 2)
        ((x (τ p.2)).re + (k (τ p.2) : ℝ) / 2))
    (hRange : SegmentDecreasingReversalRangeAt S a (n ∘ τ) (k ∘ τ) (fun i => δ (τ i)) (x ∘ τ)) :
    SegmentDecreasingReversalRangeAt S a n k δ x := by
  generalize hCount : permutationInversionCount m τ = count
  induction count using Nat.strong_induction_on generalizing τ with
  | h count ih =>
    by_cases hId : τ = 1
    · subst τ
      simpa only [Function.comp_def, Equiv.Perm.one_apply] using hRange
    obtain ⟨i, j, hij, hji⟩ := PositiveSpherical.exists_adjacent_descent hId
    let v := Equiv.swap i j
    let τ' := τ * v
    have hProd : τ' * v = τ := by simp [τ', v, mul_assoc]
    have hDesc : permutationInversionCount m τ' + 1 = permutationInversionCount m τ :=
      permutationInversionCount_mul_simpleReflection hij.symm hji
    have hLen : permutationInversionCount m (τ' * v) =
        permutationInversionCount m τ' + permutationInversionCount m v := by
      rw [hProd, show permutationInversionCount m v = 1 from
        permutationInversionCount_simpleReflection hij.symm, hDesc]
    have hlt : i < j := by omega
    have hPair : (i, j) ∈ permutationInversions m τ :=
      (mem_permutationInversions_iff _ _ _).mpr ⟨hlt, hji⟩
    have hBound : i.val + (1 + 1) ≤ m := by omega
    have hj' : (⟨i.val + 1, by omega⟩ : Fin m) = j := Fin.ext hij.symm
    have hSwapPerm : adjacentSegmentTransposition hBound = v := by
      change Equiv.swap i (⟨i.val + 1, by omega⟩ : Fin m) = Equiv.swap i j
      rw [hj']
    have hNew := hSwap hI a m i.val hBound (n ∘ τ) (k ∘ τ) (fun l => δ (τ l)) (x ∘ τ)
      (fun l => hδ (τ l)) (by simpa only [Function.comp_apply, hj'] using hInv (i, j) hPair) hRange
    dsimp only at hNew
    rw [hSwapPerm] at hNew
    have hSmall : permutationInversionCount m τ' < count := by omega
    refine ih _ hSmall τ' ?_ hNew rfl
    intro p hp
    have hMapped : (v.symm p.1, v.symm p.2) ∈ permutationInversions m τ := by
      rw [← hProd, (permutationInversions_mul_of_length_additive τ' v hLen).1]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
    simpa only [v, Equiv.symm_swap, τ', Equiv.Perm.mul_apply] using
      hInv (v.symm p.1, v.symm p.2) hMapped

/-- In the strict strip of segment centers, the reversal range from any
decreasing fine source equals the consecutive reversal range, assuming the
endpoint-pair irreducibility criterion. -/
def DiscreteSeriesCenterStripRangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  DiscreteSeriesEndpointPairIrreducibilityFor F S →
  ∀ (m : ℕ) (a : Fˣ) (n k : Fin (m + 1) → ℕ) (δ : ∀ i, Block F (n i + 1)) (x : Fin (m + 1) → ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (δ i) y) →
    (∀ i j : Fin (m + 1), i < j → -1 < (x i - x j).re) →
    SegmentDecreasingReversalRangeAt S a n k δ x

set_option maxHeartbeats 4000000 in
private theorem centerStripRange (hDom : DiscreteSeriesDominanceOrderedRangeFor F S)
    (hSwap : DiscreteSeriesAdjacentReversalRangeTransferFor F S) : DiscreteSeriesCenterStripRangeFor F S := by
  intro hI m a n k δ x hδ hStrip
  let lower (i : Fin (m + 1)) := (x i).re - (k i : ℝ) / 2
  let upper (i : Fin (m + 1)) := (x i).re + (k i : ℝ) / 2
  let τ := segmentDominanceSort lower upper
  have hUpper : Antitone (upper ∘ τ) := by
    intro i j hij
    exact neg_le_neg_iff.mp
      (Prod.Lex.monotone_fst_ofLex (Tuple.monotone_sort (fun l => toLex (-upper l, -lower l)) hij))
  refine reversalRange_of_reindexed hSwap hI a n k δ x hδ τ
    (fun p hp => segmentDominanceSort_inversion_of_centerStrip k hStrip hp) ?_
  intro u hu C π₀ t₀ A D hA hD
  exact hDom hI m a (n ∘ τ) (k ∘ τ) (fun i => δ (τ i)) (x ∘ τ) u
    (fun i => hδ (τ i)) hUpper hu A D hA hD

/-- Center-strip range equality over the two archimedean fields. -/
def DiscreteSeriesCenterStripRangeStatement : Prop :=
  DiscreteSeriesCenterStripRangeFor ℝ realParameterSystem ∧
  DiscreteSeriesCenterStripRangeFor ℂ complexParameterSystem

theorem discreteSeriesCenterStripRange : DiscreteSeriesCenterStripRangeStatement :=
  ⟨centerStripRange discreteSeriesDominanceOrderedRange.1 discreteSeriesAdjacentReversalRangeTransfer.1,
    centerStripRange discreteSeriesDominanceOrderedRange.2 discreteSeriesAdjacentReversalRangeTransfer.2⟩

end Langlands.NormalizedIntertwining.Archimedean
