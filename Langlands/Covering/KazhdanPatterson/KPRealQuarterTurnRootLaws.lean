import Langlands.Covering.KazhdanPatterson.KPRealQuarterTurnTransport

/-! # Root laws of the retwisted real quarter turn -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Langlands.GeneralLinear Langlands.Whittaker
open Langlands.GeneralLinear.PositiveSpherical
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining

namespace Langlands.KazhdanPatterson

universe v w

variable {m : ℕ} {i j : Fin (m + 1)}

variable {W : Type v} [Group W] {E : Type w} [Group E]
  {q : W →* GeneralLinear (m + 1) ℝ} {n : ℕ}
  (hn : (n : ℝ) ≠ 0) (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center W)
  (hk : ∀ z ∈ q.ker, z ^ n = 1) (hij : i.val + 1 = j.val)
  (ι : W →* E)

open Langlands.LocalFactor.Archimedean

local notation "V" => (Fin (m + 1) → ℂ)
local notation "gap" => (fun ν : V => (n : ℂ) * (ν i - ν j))
local notation "liftU" => (glUpperUnipotentSplitting n hn q hq hc hk).default.val
local notation "perm" => permutation (m + 1) ℝ (Equiv.swap i j)
local notation "J" => (fun a : Fin (m + 1) → ℝˣ => ((|(a i : ℝ)⁻¹ * (a j : ℝ)|⁻¹ : ℝ) : ℂ))
local notation "K" => (fun (w : W) (f : V → E → ℂ) (ν : V) (g : E) (t : ℝ) =>
  f ν (ι (w * liftU (kpRealSimpleRoot hij t)) * g))

open Langlands.NormalizedIntertwining.Archimedean

private def diagExp (i j : Fin (m + 1)) (t : ℝ) : Fin (m + 1) → ℝˣ :=
  adjacentDiagonal ℝ i j (Units.mk0 (Real.exp t) (Real.exp_pos t).ne')
    (Units.mk0 (Real.exp (-t)) (Real.exp_pos _).ne')

private theorem diagExp_swap (h : i ≠ j) (t : ℝ) :
    diagExp i j (-t) ∘ Equiv.swap i j = diagExp i j t := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [diagExp, adjacentDiagonal, h.symm]
  by_cases hj : k = j
  · subst k
    simp [diagExp, adjacentDiagonal, h.symm]
  simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi hj, diagExp, adjacentDiagonal, hi, hj]

private theorem jacobian_diagExp (h : i ≠ j) (t : ℝ) :
    J (diagExp i j t) = Complex.exp (2 * (t : ℂ)) := by
  simp only [diagExp, adjacentDiagonal, ite_eq_left, ite_eq_right h.symm, Units.val_mk0]
  rw [← Real.exp_neg, ← Real.exp_add, abs_of_pos (Real.exp_pos _), ← Real.exp_neg,
    Complex.ofReal_exp]
  congr 1
  push_cast
  ring

include hn hc hk hij in
private theorem quarterTurn_conj_coroot (e : Fin (m + 1) → ℝˣ) (w : W)
    (hw : q w = perm * Iwasawa.diagonalUnits e) (a : ℝ → W)
    (ha : ∀ s t, a (s + t) = a s * a t) (hp : ∀ t, q (a t) = realAnglePositiveCoroot i j t)
    (t : ℝ) : w * a t * w⁻¹ = a (-t) := by
  have hdiag (x : ℝ) : q (a x) = Iwasawa.diagonalUnits (diagExp i j x) := hp x
  have hproj (x : ℝ) : q (w⁻¹ * a (-x) * w⁻¹⁻¹) = q (a x) := by
    rw [inv_inv, map_mul, map_mul, map_inv, hw, hdiag, hdiag, mul_inv_rev,
      mul_assoc _ _ (Iwasawa.diagonalUnits (diagExp i j (-x))), mul_assoc,
      ← mul_assoc _ _ (Iwasawa.diagonalUnits e), permutation_inv_mul_diagonalUnits_mul,
      diagExp_swap (ne_of_succ hij), ← map_mul, ← map_inv, ← map_mul,
      mul_comm (diagExp i j x), inv_mul_cancel_left]
  have hpow (x : ℝ) (k : ℕ) : a x ^ k = a (k * x) := by
    induction k with
    | zero =>
      have hz := ha 0 0
      rw [zero_add] at hz
      rw [pow_zero, Nat.cast_zero, zero_mul]
      exact mul_left_cancel (show a 0 * 1 = a 0 * a 0 by rw [mul_one]; exact hz)
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, ha]
  have h := pow_eq_of_map_eq_of_central_kernel n q hc hk (hproj (t / n))
  rw [conj_pow, inv_inv, hpow, hpow, mul_neg, mul_div_cancel₀ _ hn] at h
  rw [← h]
  group

local notation "X" => (fun t => ι (liftU (kpRealSimpleRoot hij t)))

/-- Root covariance of the forward continuation after changing its flat parameter. -/
def KPRealQuarterTurnRootLawsStatement : Prop :=
  ∀ (d : RealCharacterData) (e : Fin (m + 1) → ℝˣ) (w : W),
    q w = perm * Iwasawa.diagonalUnits e →
  ∀ a : ℝ → W, (∀ s t, a (s + t) = a s * a t) → (∀ t, q (a t) = realAnglePositiveCoroot i j t) →
  ∀ F M : V → E → ℂ, (∀ ν u g, F ν (ι (liftU u) * g) = F ν g) →
    KPRealRootLaws n i j d X (ι ∘ a) F →
    IsKPSelectedLocalContinuation volume gap d.exponent.re d.lFactor.denominator M id (K w F) →
  ∀ ν ν' : V, ν' i = ν j → ν' j = ν i → -1 < d.exponent.re + (gap ν).re →
  ∀ R : V → E → ℂ, (∀ η u g, R η (ι (liftU u) * g) = R η g) →
    (∀ η t g, R η (ι (a t) * g) =
      Complex.exp (((η i - η j) - (ν' i - ν' j)) * (t : ℂ)) * R η g) →
    KPRealRootLaws n i j d.inverse X (ι ∘ a) (fun η g => R η g * M ν g)

set_option maxHeartbeats 600000 in
theorem kpRealQuarterTurnRootLaws : KPRealQuarterTurnRootLawsStatement hn hq hc hk hij ι := by
  intro d e w hw a ha hp F M hU hF hM ν ν' hi hj hν R hR hA
  constructor
  · intro η t g
    dsimp only
    rw [hR, kpRealQuarterTurnUnipotent hn hq hc hk hij ι d e w hw F M hU hM ν hν]
  intro η t g
  let B := fun ξ : V => Complex.exp ((d.exponent / (n : ℂ) + (ξ i - ξ j) + 1) * ((-t : ℝ) : ℂ))
  have hB : Differentiable ℂ B := by unfold B; fun_prop
  have he (ξ : V) (y : E) : F ξ (ι (w * a t * w⁻¹) * y) = B ξ * F ξ y := by
    rw [quarterTurn_conj_coroot hn hc hk hij e w hw a ha hp]
    exact hF.2 ξ (-t) y
  have hm := kpRealQuarterTurnCovariance hn hq hc hk hij ι d e w hw F M hU hM
    (diagExp i j t) (a t) (hp t) B hB he ν hν 1 g
  rw [map_one, mul_one, jacobian_diagExp (ne_of_succ hij)] at hm
  dsimp only [Function.comp_apply]
  rw [hA, hm, hi, hj]
  dsimp only [B]
  rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_neg]
  change _ = Complex.exp ((-d.exponent / (n : ℂ) + (η i - η j) + 1) * (t : ℂ)) * _
  congr 2
  ring

end Langlands.KazhdanPatterson
