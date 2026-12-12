import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.AddSub
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # The extremal weights in the translation of two real segments -/

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining.Archimedean

private noncomputable def spectralString (r : ℕ) (b : ℝ) (w : Fin r → ℝ) : Multiset ℝ :=
  ↑(List.ofFn fun i : Fin r => b + w i - (i.val : ℝ))

private theorem head_mem_spectralString {r : ℕ} (hr : 0 < r) (b : ℝ) (w : Fin r → ℝ) :
    b + w ⟨0, hr⟩ ∈ spectralString r b w := by
  change b + w ⟨0, hr⟩ ∈ List.ofFn (fun i : Fin r => b + w i - (i.val : ℝ))
  apply List.mem_ofFn.mpr
  exact ⟨⟨0, hr⟩, by simp⟩

private theorem unshifted_spectralString_le {r : ℕ} {a b : ℝ} (ha : a ∈ spectralString r b 0) : a ≤ b := by
  change a ∈ List.ofFn (fun i : Fin r => b + (0 : Fin r → ℝ) i - (i.val : ℝ)) at ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  simp

private theorem spectralString_cancel_shift {r : ℕ} (b c : ℝ) (w : Fin r → ℝ)
    (hw : ∀ i, w i = -c) : spectralString r (b + c) w = spectralString r b 0 := by
  unfold spectralString
  congr 2
  funext i
  rw [hw]
  simp

private noncomputable def negativeWeightSum {r : ℕ} (w : Fin r → ℝ) : ℝ :=
  ∑ i, max 0 (-w i)

private theorem negativeWeightSum_nonneg {r : ℕ} (w : Fin r → ℝ) : 0 ≤ negativeWeightSum w :=
  Finset.sum_nonneg fun i _ => le_max_left 0 (-w i)

private theorem weight_nonneg_of_negativeWeightSum_nonpos {r : ℕ} {w : Fin r → ℝ}
    (h : negativeWeightSum w ≤ 0) (i : Fin r) : 0 ≤ w i := by
  have hi : max 0 (-w i) ≤ negativeWeightSum w :=
    Finset.single_le_sum (fun j _ => le_max_left 0 (-w j)) (Finset.mem_univ i)
  linarith [le_max_right 0 (-w i)]

private theorem negativeWeightSum_const {r : ℕ} {m : ℝ} (hm : 0 ≤ m) {w : Fin r → ℝ}
    (hw : ∀ i, w i = -m) : negativeWeightSum w = (r : ℝ) * m := by
  simp [negativeWeightSum, hw, max_eq_right hm, nsmul_eq_mul]

/-- In the four strings for two rank-two real segments, retaining the target
infinitesimal spectrum forces the extremal translation weight. The shifts on
the second pair of strings are zero or the same as on the first pair. -/
def RealSegmentTranslationWeightsStatement : Prop :=
  ∀ (r s : ℕ), 0 < r → 0 < s →
    ∀ (b b' t u m m' : ℝ), 0 ≤ u → u ≤ t → |b - b'| ≤ t - u → 0 ≤ m → (m' = 0 ∨ m' = m) →
    ∀ (wPlus wMinus : Fin r → ℝ) (vPlus vMinus : Fin s → ℝ),
    Antitone wPlus → Antitone vPlus → Antitone vMinus →
    (∀ i, -m ≤ wPlus i ∧ wMinus i ≤ m) → (∀ j, -m ≤ vPlus j) →
    negativeWeightSum wPlus + negativeWeightSum wMinus + negativeWeightSum vPlus + negativeWeightSum vMinus ≤
      (r : ℝ) * m + (s : ℝ) * m' →
    (∑ i, wPlus i) + (∑ i, wMinus i) + (∑ j, vPlus j) + (∑ j, vMinus j) = 0 →
    spectralString r (b + t + m) wPlus +
        (spectralString s (b' + u + m') vPlus +
          (spectralString s (b' - u - m') vMinus + spectralString r (b - t - m) wMinus)) =
      spectralString r (b + t) 0 +
        (spectralString s (b' + u) 0 + (spectralString s (b' - u) 0 + spectralString r (b - t) 0)) →
    (∀ i, wPlus i = -m ∧ wMinus i = m) ∧ (∀ j, vPlus j = -m' ∧ vMinus j = m')

set_option maxHeartbeats 3200000 in
theorem realSegmentTranslationWeights : RealSegmentTranslationWeightsStatement := by
  intro r s hr hs b b' t u m m' hu hut hb hm hm' wPlus wMinus vPlus vMinus
    hwp hVp hVm hw hv hBudget hSum hSpectrum
  have hOrder₁ : b' + u ≤ b + t := by linarith [(abs_le.mp hb).1]
  have hOrder₂ : b' - u ≤ b' + u := by linarith
  have hOrder₃ : b - t ≤ b' - u := by linarith [(abs_le.mp hb).2]
  have hwPlus0 : wPlus ⟨0, hr⟩ ≤ -m := by
    have hmem : b + t + m + wPlus ⟨0, hr⟩ ∈ spectralString r (b + t + m) wPlus +
        (spectralString s (b' + u + m') vPlus +
          (spectralString s (b' - u - m') vMinus + spectralString r (b - t - m) wMinus)) :=
      Multiset.mem_add.mpr (Or.inl (head_mem_spectralString hr (b + t + m) wPlus))
    rw [hSpectrum] at hmem
    simp only [Multiset.mem_add] at hmem
    rcases hmem with h | h | h | h
    · linarith [unshifted_spectralString_le h]
    · linarith [unshifted_spectralString_le h]
    · linarith [unshifted_spectralString_le h]
    · linarith [unshifted_spectralString_le h]
  have hwPlus (i : Fin r) : wPlus i = -m :=
    le_antisymm ((hwp (show (⟨0, hr⟩ : Fin r) ≤ i from Nat.zero_le _)).trans hwPlus0) (hw i).1
  rw [spectralString_cancel_shift (b + t) m wPlus hwPlus] at hSpectrum
  have hTail := add_left_cancel hSpectrum
  have hvLower (j : Fin s) : -m' ≤ vPlus j := by
    rcases hm' with hzero | heq
    · rw [hzero, neg_zero]
      apply weight_nonneg_of_negativeWeightSum_nonpos (w := vPlus)
      rw [negativeWeightSum_const hm hwPlus, hzero] at hBudget
      linarith [negativeWeightSum_nonneg wMinus, negativeWeightSum_nonneg vMinus]
    · rw [heq]
      exact hv j
  have hvPlus0 : vPlus ⟨0, hs⟩ ≤ -m' := by
    have hmem : b' + u + m' + vPlus ⟨0, hs⟩ ∈ spectralString s (b' + u + m') vPlus +
        (spectralString s (b' - u - m') vMinus + spectralString r (b - t - m) wMinus) :=
      Multiset.mem_add.mpr (Or.inl (head_mem_spectralString hs (b' + u + m') vPlus))
    rw [hTail] at hmem
    simp only [Multiset.mem_add] at hmem
    rcases hmem with h | h | h
    · linarith [unshifted_spectralString_le h]
    · linarith [unshifted_spectralString_le h]
    · linarith [unshifted_spectralString_le h]
  have hvPlus (j : Fin s) : vPlus j = -m' :=
    le_antisymm ((hVp (show (⟨0, hs⟩ : Fin s) ≤ j from Nat.zero_le _)).trans hvPlus0) (hvLower j)
  rw [spectralString_cancel_shift (b' + u) m' vPlus hvPlus] at hTail
  have hTail' := add_left_cancel hTail
  have hvMinus0 : vMinus ⟨0, hs⟩ ≤ m' := by
    have hmem : b' - u - m' + vMinus ⟨0, hs⟩ ∈
        spectralString s (b' - u - m') vMinus + spectralString r (b - t - m) wMinus :=
      Multiset.mem_add.mpr (Or.inl (head_mem_spectralString hs (b' - u - m') vMinus))
    rw [hTail'] at hmem
    rcases Multiset.mem_add.mp hmem with h | h
    · linarith [unshifted_spectralString_le h]
    · linarith [unshifted_spectralString_le h]
  have hvMinus (j : Fin s) : vMinus j ≤ m' :=
    (hVm (show (⟨0, hs⟩ : Fin s) ≤ j from Nat.zero_le _)).trans hvMinus0
  have hWnonneg (i : Fin r) : 0 ≤ m - wMinus i := sub_nonneg.mpr (hw i).2
  have hVnonneg (j : Fin s) : 0 ≤ m' - vMinus j := sub_nonneg.mpr (hvMinus j)
  have hWsum : 0 ≤ ∑ i, (m - wMinus i) := Finset.sum_nonneg fun i _ => hWnonneg i
  have hVsum : 0 ≤ ∑ j, (m' - vMinus j) := Finset.sum_nonneg fun j _ => hVnonneg j
  have hRest : (∑ i, (m - wMinus i)) + (∑ j, (m' - vMinus j)) = 0 := by
    simp only [hwPlus, hvPlus, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  constructor
  · intro i
    refine ⟨hwPlus i, ?_⟩
    have hi : m - wMinus i ≤ ∑ l, (m - wMinus l) :=
      Finset.single_le_sum (fun l _ => hWnonneg l) (Finset.mem_univ i)
    linarith [hWnonneg i]
  · intro j
    refine ⟨hvPlus j, ?_⟩
    have hj : m' - vMinus j ≤ ∑ l, (m' - vMinus l) :=
      Finset.single_le_sum (fun l _ => hVnonneg l) (Finset.mem_univ j)
    linarith [hVnonneg j]

end Langlands.NormalizedIntertwining.Archimedean
