import Langlands.Representation.Archimedean.RealLanglandsConstituentDominance
import Langlands.Representation.Archimedean.RealLeviLimit

/-! # Position and block exponent sums for real standards -/

noncomputable section

open Langlands.LocalFactor.Archimedean
open scoped BigOperators

namespace Langlands.Archimedean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open GramFormula RealInducedStandardBound RealLeviChart RealLeviLimit

/-- The repeated block exponent list is the position block exponent function in order. -/
theorem realLanglandsExponentList_eq_ofFn (ds : List RealBlock) :
    realLanglandsExponentList ds = List.ofFn (fun p : Fin (realRank ds) => realPositionBlockExponent ds p) := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    cases b with
    | character d =>
      rw [show realRank (.character d :: ds) = realRank ds + 1 by
        simp [realRank_cons, RealBlock.rank, Nat.add_comm], List.ofFn_succ]
      simp only [realLanglandsExponentList, List.flatMap_cons, RealBlock.rank, List.replicate_succ,
        List.replicate_zero, List.cons_append, List.nil_append, realBlockExponent,
        Fin.val_zero, Fin.val_succ, realPositionBlockExponent]
      exact congrArg (List.cons d.exponent.re) ih
    | induced d =>
      rw [show realRank (.induced d :: ds) = realRank ds + 1 + 1 by
        simp [realRank_cons, RealBlock.rank]; omega, List.ofFn_succ, List.ofFn_succ]
      simp only [realLanglandsExponentList, List.flatMap_cons, RealBlock.rank, List.replicate_succ,
        List.replicate_zero, List.cons_append, List.nil_append, realBlockExponent,
        Fin.val_zero, Fin.val_succ, realPositionBlockExponent]
      exact congrArg (fun l => d.exponent.re :: d.exponent.re :: l) ih

theorem sum_take_realLanglandsExponentList {n : ℕ} (ds : List RealBlock) (hn : realRank ds = n)
    (k : ℕ) :
    ((realLanglandsExponentList ds).take k).sum =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).filter (fun p => p.val < k), realPositionBlockExponent ds p := by
  rw [realLanglandsExponentList_eq_ofFn ds, hn, List.sum_take_ofFn]

/-- The two positions in a rank-two block have opposite real corrections to the
repeated block exponent. A weight constant on the pair cancels those corrections. -/
theorem sum_weighted_realPositionExponent (ds : List RealBlock) (w : ℕ → ℝ)
    (hw : ∀ (p : ℕ) (d : ComplexCharacterData), realInducedBlockAt ds p = some d → w (p + 1) = w p) :
    (∑ p : Fin (realRank ds), w p * (realPositionExponent ds p).re) =
      ∑ p : Fin (realRank ds), w p * realPositionBlockExponent ds p := by
  induction ds generalizing w with
  | nil => simp [realRank_nil]
  | cons b ds ih =>
    cases b with
    | character d =>
      rw [show realRank (.character d :: ds) = realRank ds + 1 by
        simp [realRank_cons, RealBlock.rank, Nat.add_comm]]
      simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, realPositionBlockExponent,
        realPositionExponent]
      congr 1
      exact ih (fun p => w (p + 1)) (fun p e hp => hw (p + 1) e hp)
    | induced d =>
      rw [show realRank (.induced d :: ds) = realRank ds + 1 + 1 by
        simp [realRank_cons, RealBlock.rank]; omega]
      simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, realPositionBlockExponent,
        realPositionExponent]
      have ht := ih (fun p => w (p + 1 + 1)) (fun p e hp => hw (p + 2) e hp)
      rw [ht, hw 0 d rfl]
      simp only [Complex.add_re, Complex.sub_re]
      ring

/-- Tied complex position exponents up to permutation imply equality of the total
real inducing exponent sums written with block ranks. -/
theorem realLanglandsExponentList_sum_eq_of_positionPerm {n : ℕ} {ds es : List RealBlock}
    (hd : realRank ds = n) (he : realRank es = n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ p : Fin n, realPositionExponent es p = realPositionExponent ds (σ p)) :
    (realLanglandsExponentList es).sum = (realLanglandsExponentList ds).sum := by
  have hdw := sum_weighted_realPositionExponent ds (fun _ => 1) (fun _ _ _ => rfl)
  have hew := sum_weighted_realPositionExponent es (fun _ => 1) (fun _ _ _ => rfl)
  rw [hd] at hdw
  rw [he] at hew
  simp only [one_mul] at hdw hew
  rw [realLanglandsExponentList_eq_ofFn ds, realLanglandsExponentList_eq_ofFn es, hd, he,
    List.sum_ofFn, List.sum_ofFn, ← hdw, ← hew]
  calc (∑ p : Fin n, (realPositionExponent es p).re) =
      ∑ p : Fin n, (realPositionExponent ds (σ p)).re := Finset.sum_congr rfl fun p _ => by rw [hσ]
    _ = ∑ p : Fin n, (realPositionExponent ds p).re := Equiv.sum_comp σ (fun p : Fin n => (realPositionExponent ds p).re)

/-- An admissible positive Levi scale is constant on both positions of each
rank-two standard block, so its weights do not see the opposite corrections. -/
def RealLeviPositionExponentSumStatement : Prop :=
  ∀ (c : ℕ) (sz : Fin c → ℕ) (ds : List RealBlock), realRank ds = ∑ j, sz j →
    (∀ p q : Fin (∑ j, sz j), cls sz p < cls sz q →
      realPositionBlockExponent ds q < realPositionBlockExponent ds p) →
    (∑ p : Fin (∑ j, sz j), (cls sz p : ℝ) * (realPositionExponent ds p).re) =
      ∑ p : Fin (∑ j, sz j), (cls sz p : ℝ) * realPositionBlockExponent ds p

theorem realLeviPositionExponentSum : RealLeviPositionExponentSumStatement := by
  intro c sz ds hd hstrict
  let N := ∑ j, sz j
  let w (p : ℕ) : ℝ := if hp : p < N then (cls sz ⟨p, hp⟩ : ℝ) else 0
  have hw (p : ℕ) (d : ComplexCharacterData) (hp : realInducedBlockAt ds p = some d) :
      w (p + 1) = w p := by
    have hN : p + 1 < ∑ j, sz j := hd ▸ realInducedBlockAt_lt hp
    have h := slots_cls_eq hstrict _ (mkSlot_mem_slots hp hN)
    dsimp only [mkSlot] at h
    dsimp only [w]
    rw [dite_eq_left hN, dite_eq_left (show p < N by dsimp [N]; omega), h]
  have hsum := sum_weighted_realPositionExponent ds w hw
  rw [hd] at hsum
  have he (p : Fin N) : w p = (cls sz p : ℝ) := by
    simp only [w, dite_eq_left p.isLt]
    rfl
  simpa only [he] using hsum

end Langlands.Archimedean
