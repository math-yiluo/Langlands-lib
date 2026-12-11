import Langlands.Shimura.PEL.HarrisWeylLeadingTermStatement
import Mathlib.Analysis.Normed.Field.Lemmas

/-! # Proof of the extremal term calculation -/

noncomputable section

open scoped Classical
open Filter Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u

variable {I : Type u} [Fintype I] {n : ℕ} (d : I) (hn : 0 < n)

local notation "j₋" => (⟨n - 1, by omega⟩ : Fin n)
local notation "W" => (I → Equiv.Perm (Fin n))

/-- Scaling the negative diagonal line extracts its corresponding power in a weight monomial. -/
theorem harrisScaledDiagonalMonomial (x : I → Fin n → ℂ) (a : I → Fin n → ℤ)
    (p : W) (z : ℂ) :
    (∏ τ, ∏ i, harrisScaleLastDiagonal d hn x z τ ((p τ).symm i) ^ a τ i) =
      z ^ a d (p d j₋) * ∏ τ, ∏ i, x τ ((p τ).symm i) ^ a τ i := by
  let b (τ : I) (i : Fin n) : ℂ := if τ = d ∧ i = p d j₋ then z ^ a τ i else 1
  have hb (τ : I) (i : Fin n) :
      harrisScaleLastDiagonal d hn x z τ ((p τ).symm i) ^ a τ i =
        b τ i * x τ ((p τ).symm i) ^ a τ i := by
    by_cases h : τ = d
    · subst τ
      by_cases hi : i = p d j₋
      · subst i
        simp [harrisScaleLastDiagonal, b, mul_zpow]
      · have hnot : (p d).symm i ≠ j₋ := fun h' => hi ((p d).symm_apply_eq.mp h')
        simp [harrisScaleLastDiagonal, b, hi, hnot]
    · simp [harrisScaleLastDiagonal, b, h]
  simp_rw [hb, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single d]
  · simp only [b, true_and]
    rw [Finset.prod_eq_single (p d j₋)]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  · intro τ _ hτ
    simp [b, hτ]
  · simp

private theorem denominator_lastZero (x : I → Fin n → ℂ) (hx : ∀ τ i, x τ i ≠ 0) :
    (∏ i : {i : Fin n // i.val < n - 1}, (1 - x d j₋ / x d i.val)) *
      harrisWeylDenominator (harrisScaleLastDiagonal d hn x 0) = harrisWeylDenominator x := by
  let q (τ : I) (i j : Fin n) : ℂ := if τ = d ∧ j = j₋ then 1 - x τ j / x τ i else 1
  let y := harrisScaleLastDiagonal d hn x 0
  have hy (τ : I) (i j : Fin n) (hij : i < j) :
      q τ i j * (y τ i - y τ j) = x τ i - x τ j := by
    have hi : i ≠ j₋ := by
      intro h
      rw [h] at hij
      have hj := j.isLt
      change n - 1 < j.val at hij
      omega
    by_cases hτ : τ = d
    · subst τ
      by_cases hj : j = j₋
      · rw [hj]
        simp [q, y, harrisScaleLastDiagonal, hi, sub_mul, div_mul_cancel₀ _ (hx d i)]
      · simp [q, y, harrisScaleLastDiagonal, hi, hj]
    · simp [q, y, harrisScaleLastDiagonal, hτ]
  have hq : (∏ τ, ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, q τ i j) =
      ∏ i : {i : Fin n // i.val < n - 1}, (1 - x d j₋ / x d i.val) := by
    rw [Finset.prod_eq_single d]
    · have hprod (i : Fin n) : (∏ j ∈ Finset.Ioi i, q d i j) =
          if i.val < n - 1 then 1 - x d j₋ / x d i else 1 := by
        by_cases hi : i.val < n - 1
        · rw [ite_eq_left hi, Finset.prod_eq_single j₋]
          · simp [q]
          · intro j _ hj
            simp [q, hj]
          · exact fun h => (h (Finset.mem_Ioi.mpr hi)).elim
        · rw [ite_eq_right hi]
          apply Finset.prod_eq_one
          intro j hj
          have hj' : j ≠ j₋ := by
            intro h
            rw [h] at hj
            have hj' : i < j₋ := Finset.mem_Ioi.mp hj
            exact hi hj'
          simp [q, hj']
      simp_rw [hprod]
      rw [← Finset.prod_filter, ← Finset.prod_subtype_eq_prod_filter]
      simp
    · intro τ _ hτ
      simp [q, hτ]
    · simp
  rw [← hq, harrisWeylDenominator_eq_prod, harrisWeylDenominator_eq_prod]
  simp_rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => Finset.prod_congr rfl fun i _ =>
    Finset.prod_congr rfl fun j hj => ?_
  exact hy τ i j (Finset.mem_Ioi.mp hj)

set_option maxHeartbeats 600000 in
theorem harrisWeylLeadingTerm : HarrisWeylLeadingTermStatement d hn := by
  intro x a F c hx ha hF h
  let Y := harrisScaleLastDiagonal d hn x
  let M (p : W) : ℂ := ∏ τ, ∏ i, x τ ((p τ).symm i) ^ a τ i
  let e (p : W) : ℕ := (a d (p d j₋) - a d j₋).toNat
  have he (p : W) : (e p : ℤ) = a d (p d j₋) - a d j₋ := by
    by_cases hp : p d j₋ = j₋
    · simp [e, hp]
    · exact Int.toNat_of_nonneg (sub_nonneg.mpr (ha _ hp).le)
  let U (z : ℂ) := harrisWeylDenominator (Y z) * F z
  let V (z : ℂ) := c * ∑ p : W, harrisWeylSign ℂ p * (z ^ e p * M p)
  have hEq (z : ℂ) (hz : z ≠ 0) : U z = V z := by
    have hh := h z hz
    simp_rw [harrisFullWeylAlternant, harrisScaledDiagonalMonomial d hn x a] at hh
    apply mul_left_cancel₀ (zpow_ne_zero _ hz)
    change z ^ a d j₋ * U z = z ^ a d j₋ * V z
    rw [show z ^ a d j₋ * U z = harrisWeylDenominator (Y z) * (z ^ a d j₋ * F z) by
      dsimp [U]; ac_rfl]
    rw [hh]
    dsimp [V]
    rw [mul_left_comm (z ^ a d j₋) c]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← zpow_natCast, he, zpow_sub₀ hz]
    field_simp [zpow_ne_zero _ hz]
    rfl
  have hU : Continuous U := by
    simp only [U, harrisWeylDenominator_eq_prod]
    refine Continuous.mul (continuous_finsetProd _ fun τ _ => continuous_finsetProd _ fun i _ =>
      continuous_finsetProd _ fun j _ => ?_) hF
    apply Continuous.sub <;> (simp only [Y, harrisScaleLastDiagonal]; split <;> fun_prop)
  have hV : Continuous V := by
    exact continuous_const.mul (continuous_finsetSum _ fun p _ =>
      continuous_const.mul ((continuous_id.pow (e p)).mul continuous_const))
  have hlim : U 0 = V 0 := by
    have hEv : U =ᶠ[𝓝[≠] (0 : ℂ)] V :=
      eventually_nhdsWithin_of_forall (fun z hz => hEq z hz)
    exact tendsto_nhds_unique_of_eventuallyEq
      (hU.continuousAt.continuousWithinAt) (hV.continuousAt.continuousWithinAt) hEv
  have hV0 : V 0 = c * harrisSignatureWeylAlternant d hn
      (fun y => ∏ τ, ∏ j, y τ j ^ a τ j) x := by
    dsimp [V, harrisSignatureWeylAlternant]
    congr 1
    let K := harrisSignatureWeylSubgroup d hn
    have hsum : (∑ p : K, harrisWeylSign ℂ p.val * M p.val) =
        ∑ p : W, if p ∈ K then harrisWeylSign ℂ p * M p else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
      simp
    change _ = ∑ p : K, harrisWeylSign ℂ p.val * M p.val
    rw [hsum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p d j₋ = j₋
    · have hp' : p ∈ K := hp
      simp [e, hp, hp']
    · have hp' : p ∉ K := hp
      have hpos : e p ≠ 0 := by have := ha _ hp; have := he p; omega
      simp [hpos, hp']
  rw [hV0] at hlim
  rw [← hlim, ← denominator_lastZero d hn x hx]
  dsimp [U, Y]
  ac_rfl

end Langlands.Shimura.KottwitzReal
