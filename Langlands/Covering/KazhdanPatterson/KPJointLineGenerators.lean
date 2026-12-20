import Langlands.Covering.KazhdanPatterson.KPJointScaledRows
import Langlands.Covering.KazhdanPatterson.KPRankTwoTameWords
import Langlands.Analysis.OperatorTraceIsometry

/-! # From the three tame Hecke actions to all spectral word multipliers -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open MeasureTheory
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open RankTwoMoments

variable {I W : Type} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {v : I → ℝ → W → Pair} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Words" => List (W × ℕ × ℤ)
local notation "Letters" => List (W × Fin 3 × Bool)
local notation "E" => Lp ℂ 2 (Measure.count.prod volume : Measure (I × ℝ))

/-- The synthesis map converts three multipliers into the corresponding
normalized tame actions. The last action uses the adjoint determinant test. -/
structure TameLineSynthesis (hv : ∀ i w, UnitaryLine fun t => v i t w) (q : W → ℕ)
    (T : Letters → H →L[ℂ] H) (S : E →L[ℂ] H) : Prop where
  trace : ∀ w x, (Real.sqrt (q w) : ℂ)⁻¹ • T [(w,1,false)] (S x) =
    S (unitaryWordMultiplier hv [(w,1,0)] x)
  det : ∀ w x, T [(w,2,false)] (S x) = S (unitaryWordMultiplier hv [(w,0,1)] x)
  invDet : ∀ w x, T [(w,2,true)] (S x) = S (unitaryWordMultiplier hv [(w,0,-1)] x)

private theorem letters_replicate {a : W × ℕ × ℤ} {b : W × Fin 3 × Bool}
    (ha : tameLetters [a] = [b]) (m : ℕ) :
    tameLetters (List.replicate m a) = List.replicate m b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.replicate_succ, ← List.singleton_append,
      show tameLetters ([a] ++ List.replicate m a) = tameLetters [a] ++ tameLetters (List.replicate m a)
        from List.flatMap_append, ha, ih, List.singleton_append]

variable {hv : ∀ i w, UnitaryLine fun t => v i t w} {q : W → ℕ}
    {T : List (W × Fin 3 × Bool) → H →L[ℂ] H}
    {S : Lp ℂ 2 (Measure.count.prod volume : Measure (I × ℝ)) →L[ℂ] H}

/-- Multiplicativity in list order suffices. No commutation relation among the
operators on the ambient space is needed. -/
theorem TameLineSynthesis.word (h : TameLineSynthesis hv q T S)
    (h₀ : T [] = 1) (happend : ∀ l r, T (l ++ r) = T l * T r) (l : Words) (x : E) :
    tameScale q l • T (tameLetters l) (S x) = S (unitaryWordMultiplier hv l x) := by
  let P := fun r : Words => ∀ y, tameScale q r • T (tameLetters r) (S y) = S (unitaryWordMultiplier hv r y)
  have hnil : P [] := by
    intro y
    simp [tameLetters, tameScale, h₀]
  have happ {r s : Words} (hr : P r) (hs : P s) : P (r ++ s) := by
    intro y
    rw [show tameScale q (r ++ s) = tameScale q r * tameScale q s by simp [tameScale],
      show tameLetters (r ++ s) = tameLetters r ++ tameLetters s from List.flatMap_append,
      happend, mul_apply_eq_comp, mul_smul, ← map_smul, hs, hr,
      unitaryWordMultiplier_append, mul_apply_eq_comp]
  have hrep {a : W × ℕ × ℤ} (ha : P [a]) (m : ℕ) : P (List.replicate m a) := by
    induction m with
    | zero => exact hnil
    | succ m ih => rw [List.replicate_succ]; exact happ ha ih
  have hsingle (w : W) (m : ℕ) (k : ℤ) : P [(w,m,k)] := by
    let e : ℤ := if k < 0 then -1 else 1
    let r := List.replicate m ((w,1,0) : W × ℕ × ℤ) ++ List.replicate k.natAbs (w,0,e)
    have htr : P [(w,1,0)] := by
      intro y
      simpa [tameScale, tameLetters] using h.trace w y
    have hdet : P [(w,0,e)] := by
      intro y
      dsimp only [e]
      split
      · simpa [tameScale, tameLetters] using h.invDet w y
      · simpa [tameScale, tameLetters] using h.det w y
    have hr : P r := happ (hrep htr m) (hrep hdet k.natAbs)
    have ht : tameLetters [(w,m,k)] = tameLetters r := by
      have hd : tameLetters [(w,0,e)] = [(w,2,decide (k < 0))] := by
        by_cases hk : k < 0 <;> simp [e,hk,tameLetters]
      have ht' : tameLetters [(w,1,0)] = [(w,1,false)] := by simp [tameLetters]
      dsimp only [r]
      rw [show ∀ s t : Words, tameLetters (s ++ t) = tameLetters s ++ tameLetters t
          from fun _ _ => List.flatMap_append,
        letters_replicate ht', letters_replicate hd]
      simp [tameLetters]
    have hq : tameScale q [(w,m,k)] = tameScale q r := by
      simp [r, tameScale, List.prod_replicate]
    have hm : unitaryWordMultiplier hv [(w,m,k)] = unitaryWordMultiplier hv r := by
      ext1 y
      apply Lp.ext
      filter_upwards [unitaryWordMultiplier_apply hv [(w,m,k)] y,
        unitaryWordMultiplier_apply hv r y] with z hz hz'
      rw [hz, hz']
      cases k <;> simp [r, e, RankTwoMoments.word, List.prod_replicate, zpow_negSucc]
    intro y
    rw [ht,hq,hm,hr]
  suffices P l from this x
  induction l with
  | nil => exact hnil
  | cons a l ih => exact happ (hsingle a.1 a.2.1 a.2.2) ih

open Langlands.Analysis.OperatorIdeals

/-- Transport the factorization of the empty word across a unitary map. -/
theorem TameLineSynthesis.factor {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (h : TameLineSynthesis hv q T S)
    (h₀ : T [] = 1) (happend : ∀ l r, T (l ++ r) = T l * T r)
    (U : L ≃ₗᵢ[ℂ] H) {J : H →L[ℂ] H} {A : E →L[ℂ] L} {C : L →L[ℂ] E}
    (ha : ∀ x, S x = U (A x)) (hj : ∀ y, J (U y) = S (C y)) (l : Words) :
    tameScale q l • isometryConj U.symm (T (tameLetters l) * J) =
      A ∘L unitaryWordMultiplier hv l ∘L C := by
  ext1 y
  change tameScale q l • U.symm (T (tameLetters l) (J (U y))) = A (unitaryWordMultiplier hv l (C y))
  rw [hj, ← map_smul, h.word h₀ happend, ha, U.symm_apply_apply]

end Langlands.KazhdanPatterson.KPTraceCoverData
