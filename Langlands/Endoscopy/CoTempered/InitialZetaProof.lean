import Langlands.Endoscopy.CoTempered.InitialZeta
import Langlands.Endoscopy.Parameter.GammaProduct
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Special values and cancellation of weights in the initial case -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.LocalFactor Filter
open scoped _root_.Topology
open scoped Classical

namespace ZetaCalculation

variable {q : ℝ} {a : ℤ} {d n : ℕ} {z : ℂ}

private theorem root_gt (hq : 1 < q) : 1 < Real.sqrt q := by
  simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hq

private theorem root_ne (hq : 1 < q) : (Real.sqrt q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (root_gt hq)).ne'

private theorem den_ne (hq : 1 < q) (hz : ‖z‖ = 1)
    (hne : z ≠ 1 ∨ a ≠ (↑(d - 1) : ℤ)) :
    1 - z * ((Real.sqrt q : ℂ) ^ a / (Real.sqrt q : ℂ) ^ (d - 1)) ≠ 0 := by
  intro h
  have hr := root_ne hq
  have ha := zpow_ne_zero a hr
  have hb := pow_ne_zero (d - 1) hr
  have he : (Real.sqrt q : ℂ) ^ (d - 1) = z * (Real.sqrt q : ℂ) ^ a := by
    rw [sub_eq_zero, ← mul_div_assoc, eq_div_iff hb, one_mul] at h
    exact h
  have hh := congrArg norm he
  rw [norm_pow, norm_mul, hz, one_mul, norm_zpow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hh
  have heq : a = (↑(d - 1) : ℤ) := by
    apply (zpow_right_strictMono₀ (root_gt hq)).injective
    simpa using hh.symm
  rw [heq, zpow_natCast] at he
  have hz1 : z = 1 := mul_right_cancel₀ hb (he.symm.trans (one_mul _).symm)
  exact hne.elim (· hz1) (· heq)

private theorem base_analytic (hq : 1 < q) (hz : z ≠ 0) (a : ℤ) (d : ℕ) :
    AnalyticAt ℂ (fun s : ℂ => (-(Real.sqrt q : ℂ) ^ a /
      ((Real.sqrt q : ℂ) * z * Complex.exp (-s * Real.log q))) ^ (d - 1)) 0 := by
  have ht : AnalyticAt ℂ (fun s : ℂ => Complex.exp (-s * Real.log q)) 0 :=
    (analyticAt_id.neg.mul analyticAt_const).cexp'
  exact (analyticAt_const.div (analyticAt_const.mul ht)
    (mul_ne_zero (mul_ne_zero (root_ne hq) hz) (Complex.exp_ne_zero _))).pow _

private theorem regular (hq : 1 < q) (hz : ‖z‖ = 1)
    (hne : z ≠ 1 ∨ a ≠ (↑(d - 1) : ℤ)) :
    AnalyticAt ℂ (zetaTerm q z a d) 0 := by
  have hz' := norm_ne_zero_iff.mp (hz ▸ one_ne_zero : ‖z‖ ≠ 0)
  have ht : AnalyticAt ℂ (fun s : ℂ => Complex.exp (-s * Real.log q)) 0 :=
    (analyticAt_id.neg.mul analyticAt_const).cexp'
  have h (w : ℂ) : AnalyticAt ℂ (fun s : ℂ => 1 - z * Complex.exp (-s * Real.log q) * w) 0 :=
    analyticAt_const.sub ((analyticAt_const.mul ht).mul analyticAt_const)
  refine ((base_analytic hq hz' a d).mul (h _)).div (h _) ?_
  simpa using den_ne hq hz hne

private theorem exp_ne (hq : 1 < q) :
    ∀ᶠ s : ℂ in 𝓝[≠] 0, Complex.exp (-s * Real.log q) ≠ 1 := by
  have h := (((hasDerivAt_id' (0 : ℂ)).neg.mul_const (Real.log q : ℂ)).cexp)
  have hl : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
  simpa using h.eventually_ne (by simp [hl])

private theorem value_pow (hq : 1 < q) (a : ℤ) (hd : 0 < d) :
    ((Real.sqrt q : ℂ) ^ a / (Real.sqrt q : ℂ)) ^ (d - 1) *
      ((Real.sqrt q : ℂ) ^ (d - 1) / (Real.sqrt q : ℂ) ^ a) =
      (Real.sqrt q : ℂ) ^ (a * ((d : ℤ) - 2)) := by
  have hr := root_ne hq
  rw [div_pow, div_mul_div_comm, mul_comm ((Real.sqrt q : ℂ) ^ (d - 1)) ((Real.sqrt q : ℂ) ^ a), mul_div_mul_right _ _ (pow_ne_zero (d-1) hr)]
  rw [show a * ((d : ℤ) - 2) = a * (↑(d-1) : ℤ) - a by
    rw [Nat.cast_sub hd, Nat.cast_one]; ring, zpow_sub₀ hr, zpow_mul, zpow_natCast]

private theorem factor (A R B z : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hz : z ≠ 0) (k : ℕ) :
    (-A / (R * z)) ^ k * (1 - z * (B / A)) / (1 - z * (A / B)) =
      ((A / R) ^ k * (B / A)) * ((-1 / z) ^ k * (-z)) *
        ((1 - z⁻¹ * (A / B)) / (1 - z * (A / B))) := by
  have e : 1 - z * (B / A) = B / A * (-z) * (1 - z⁻¹ * (A / B)) := by
    field_simp
    ring
  rw [show -A / (R * z) = A / R * (-1 / z) by rw [div_mul_div_comm, mul_neg_one],
    mul_pow, e]
  ring

private theorem at_zero (hq : 1 < q) (hz : z ≠ 0) (a : ℤ) (hd : 0 < d) :
    zetaTerm q z a d 0 = (Real.sqrt q : ℂ) ^ (a * ((d : ℤ) - 2)) *
      ((-1 / z) ^ (d - 1) * (-z)) *
      ((1 - z⁻¹ * ((Real.sqrt q : ℂ) ^ a / (Real.sqrt q : ℂ) ^ (d - 1))) /
        (1 - z * ((Real.sqrt q : ℂ) ^ a / (Real.sqrt q : ℂ) ^ (d - 1)))) := by
  simp only [zetaTerm, neg_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [factor _ _ _ _ (zpow_ne_zero _ (root_ne hq)) (pow_ne_zero _ (root_ne hq)) hz,
    value_pow hq a hd]

private theorem pair (hq : 1 < q) (hd : 0 < d) (a : ℤ) (hz : ‖z‖ = 1) (hne : z ≠ z⁻¹) :
    ExtendsAtZero (fun s => zetaTerm q z a d s * zetaTerm q z⁻¹ a d s)
      (((Real.sqrt q : ℂ) ^ (a * ((d : ℤ) - 2))) ^ 2) := by
  have hz0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero : ‖z‖ ≠ 0)
  have hz1 : z ≠ 1 := by rintro rfl; simp at hne
  have hw1 : z⁻¹ ≠ 1 := inv_ne_one.mpr hz1
  have hw : ‖z⁻¹‖ = 1 := by simp [hz]
  have hf := regular (a := a) (d := d) hq hz (.inl hz1)
  have hg := regular (a := a) (d := d) hq hw (.inl hw1)
  refine ⟨_, hf.mul hg, ?_, EventuallyEq.rfl⟩
  have hf' := den_ne (a := a) (d := d) hq hz (.inl hz1)
  have hg' := den_ne (a := a) (d := d) hq hw (.inl hw1)
  rw [Pi.mul_apply, at_zero hq hz0 a hd, at_zero hq (inv_ne_zero hz0) a hd, inv_inv]
  generalize (Real.sqrt q : ℂ) ^ (a * ((d : ℤ) - 2)) = v
  generalize (1 - z * ((Real.sqrt q : ℂ) ^ a / (Real.sqrt q : ℂ) ^ (d - 1))) = x at hf' ⊢
  generalize (1 - z⁻¹ * ((Real.sqrt q : ℂ) ^ a / (Real.sqrt q : ℂ) ^ (d - 1))) = y at hg' ⊢
  have hp : (-1 / z) ^ (d - 1) * (-1 / z⁻¹) ^ (d - 1) = 1 := by
    rw [← mul_pow, div_mul_div_comm, mul_inv_cancel₀ hz0]
    simp
  calc
    _ = v ^ 2 * ((-1 / z) ^ (d - 1) * (-1 / z⁻¹) ^ (d - 1)) * (z * z⁻¹) *
        (y / x * (x / y)) := by ring
    _ = _ := by rw [hp, mul_inv_cancel₀ hz0, div_mul_div_cancel₀ hf', div_self hg']; ring

private theorem minus_one (hq : 1 < q) (hd : 0 < d) (a : ℤ) :
    ExtendsAtZero (zetaTerm q (-1) a d) ((Real.sqrt q : ℂ) ^ (a * ((d : ℤ) - 2))) := by
  have hn : ‖(-1 : ℂ)‖ = 1 := by simp
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  have hf := regular (a := a) (d := d) hq hn (.inl hne)
  refine ⟨_, hf, ?_, EventuallyEq.rfl⟩
  have h := den_ne (a := a) (d := d) hq hn (.inl hne)
  rw [at_zero hq (by norm_num) a hd, inv_neg, inv_one, div_self h]
  simp

private def sign (a : ℤ) (d : ℕ) : ℂ :=
  if a = (d : ℤ) - 1 then (-1 : ℂ) ^ (d - 1) else (-1 : ℂ) ^ d

private theorem one_value (hq : 1 < q) (hd : 0 < d) (a : ℤ) :
    ExtendsAtZero (zetaTerm q 1 a d) (sign a d * (Real.sqrt q : ℂ) ^ (a * ((d : ℤ) - 2))) := by
  have hn : ‖(1 : ℂ)‖ = 1 := norm_one
  have hcast : (↑(d - 1) : ℤ) = (d : ℤ) - 1 := by omega
  by_cases ha : a = (d : ℤ) - 1
  · have hAB : (Real.sqrt q : ℂ) ^ a = (Real.sqrt q : ℂ) ^ (d - 1) := by
      rw [ha, ← hcast, zpow_natCast]
    have hB := pow_ne_zero (d - 1) (root_ne hq)
    refine ⟨_, base_analytic hq (z := 1) one_ne_zero a d, ?_, ?_⟩
    · rw [sign, ite_eq_left ha, ← value_pow hq a hd, hAB, div_self hB]
      simp only [neg_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [neg_div, neg_eq_neg_one_mul (_ / _), mul_pow]
    · filter_upwards [exp_ne hq] with s hs
      simp only [zetaTerm, hAB, div_self hB, one_mul, mul_one]
      exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr (Ne.symm hs))
  · have hne : a ≠ (↑(d - 1) : ℤ) := by rwa [hcast]
    have hf := regular (a := a) (d := d) hq hn (.inr hne)
    refine ⟨_, hf, ?_, EventuallyEq.rfl⟩
    have h := den_ne (a := a) (d := d) hq hn (.inr hne)
    rw [at_zero hq one_ne_zero a hd, inv_one, div_self h, sign, ite_eq_right ha, div_one, mul_one,
      ← pow_succ, Nat.sub_add_cancel hd, mul_comm]

private theorem mul_ext {f g : ℂ → ℂ} {v w : ℂ} (hf : ExtendsAtZero f v)
    (hg : ExtendsAtZero g w) : ExtendsAtZero (fun s => f s * g s) (v * w) := by
  obtain ⟨F, hF, eF, pF⟩ := hf
  obtain ⟨G, hG, eG, pG⟩ := hg
  exact ⟨_, hF.mul hG, by rw [Pi.mul_apply, eF, eG], pF.mul pG⟩

private theorem spectral (hq : 1 < q) (hd : 0 < d) (a : ℤ) (X : Multiset ℂ)
    (hu : ∀ z ∈ X, ‖z‖ = 1) (hi : X.map (·⁻¹) = X) :
    ExtendsAtZero (fun s => (X.map fun z => zetaTerm q z a d s).prod)
      (sign a d ^ X.count 1 * ((Real.sqrt q : ℂ) ^ (a * ((d : ℤ) - 2))) ^ X.card) := by
  induction X using Multiset.strongInductionOn with
  | _ X ih =>
    cases X using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.count_zero,
        Multiset.card_zero, pow_zero, one_mul]
      exact ⟨_, analyticAt_const, rfl, EventuallyEq.rfl⟩
    | cons z X _ =>
      have hz := hu z (Multiset.mem_cons_self _ _)
      have hu' (w) (hw : w ∈ X) := hu w (Multiset.mem_cons_of_mem hw)
      have hz0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero : ‖z‖ ≠ 0)
      rw [Multiset.map_cons] at hi
      by_cases he : z = z⁻¹
      · rw [← he, Multiset.cons_inj_right] at hi
        have hr := ih X (Multiset.lt_cons_self _ _) hu' hi
        have hsq : z ^ 2 = 1 := by
          rw [sq, mul_eq_one_iff_eq_inv₀ hz0, he.symm]
        rcases sq_eq_one_iff.mp hsq with rfl | rfl
        · simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.count_cons,
            ↓reduceIte, Multiset.card_cons, pow_succ]
          convert mul_ext (one_value hq hd a) hr using 1
          ring
        · have hn : (1 : ℂ) ≠ -1 := by norm_num
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.count_cons,
            hn, ↓reduceIte, Nat.add_zero, Multiset.card_cons, pow_succ]
          convert mul_ext (minus_one hq hd a) hr using 1
          ring
      · have hw : z⁻¹ ∈ X := by
          have h : z⁻¹ ∈ z ::ₘ X := hi ▸ Multiset.mem_cons_self _ _
          exact (Multiset.mem_cons.mp h).resolve_left (Ne.symm he)
        obtain ⟨Y,rfl⟩ := Multiset.exists_cons_of_mem hw
        rw [Multiset.map_cons, inv_inv, Multiset.cons_swap, Multiset.cons_inj_right,
          Multiset.cons_inj_right] at hi
        have hr := ih Y ((Multiset.lt_cons_self _ _).trans (Multiset.lt_cons_self _ _))
          (fun w hw => hu' w (Multiset.mem_cons_of_mem hw)) hi
        have hz1 : 1 ≠ z := by rintro rfl; simp at he
        have hw1 : 1 ≠ z⁻¹ := Ne.symm (inv_ne_one.mpr hz1.symm)
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.count_cons,
          hz1, hw1, ↓reduceIte, Nat.add_zero, Multiset.card_cons, pow_succ, ← mul_assoc]
        convert mul_ext (pair hq hd a hz he) hr using 1
        ring

private theorem zpow_sum {r : ℂ} (hr : r ≠ 0) (I : Finset ℕ) (e : ℕ → ℤ) :
    (∏ i ∈ I, r ^ e i) = r ^ ∑ i ∈ I, e i := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hr]

private theorem weight_prod (hq : 1 < q) (n d : ℕ) :
    (∏ i ∈ Finset.range n,
      (Real.sqrt q : ℂ) ^ ((2 * (i : ℤ) + 1 - (n : ℤ)) * ((d : ℤ) - 2))) = 1 := by
  let w (i : ℕ) : ℤ := 2 * (i : ℤ) + 1 - (n : ℤ)
  have hs : (∑ i ∈ Finset.range n, w i) = -(∑ i ∈ Finset.range n, w i) := by
    rw [← Finset.sum_neg_distrib]
    exact (Finset.sum_range_reflect w n).symm.trans (Finset.sum_congr rfl fun i hi => by
      rw [Finset.mem_range] at hi
      dsimp [w]
      omega)
  have h0 : (∑ i ∈ Finset.range n, w i) = 0 := by omega
  rw [zpow_sum (root_ne hq), ← Finset.sum_mul, show
    (∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1 - (n : ℤ))) = 0 from h0, zero_mul, zpow_zero]

private theorem sign_prod (hn : 0 < n) (hd : 0 < d) :
    (∏ i ∈ Finset.range n, sign (2 * (i : ℤ) + 1 - (n : ℤ)) d) = blockSign n d := by
  have hs (a : ℤ) : sign a d = (-1 : ℂ)^d * (if a = (d : ℤ) - 1 then -1 else 1) := by
    unfold sign
    split
    · exact (show (-1 : ℂ)^d * -1 = (-1 : ℂ)^(d-1) by
        conv => lhs; rw [← Nat.sub_add_cancel hd, pow_succ]
        ring).symm
    · rw [mul_one]
  have hδ : (∏ i ∈ Finset.range n,
      if 2 * (i : ℤ) + 1 - (n : ℤ) = (d : ℤ) - 1 then (-1 : ℂ) else 1) =
      if (Even n ↔ Even d) ∧ d ≤ n then -1 else 1 := by
    split
    next h =>
      simp only [Nat.even_iff] at h
      let j := (n+d)/2 - 1
      have hj : j ∈ Finset.range n := by rw [Finset.mem_range]; dsimp [j]; omega
      have he (i : ℕ) : 2 * (i : ℤ) + 1 - (n : ℤ) = (d : ℤ) - 1 ↔ i = j := by
        dsimp [j]
        omega
      simp only [he]
      exact (Finset.prod_ite_eq' _ j (fun _ => (-1 : ℂ))).trans (ite_eq_left hj)
    next h =>
      simp only [Nat.even_iff] at h
      exact Finset.prod_eq_one fun i hi => ite_eq_right (by rw [Finset.mem_range] at hi; omega)
  simp only [hs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hδ]
  rw [← pow_mul, neg_one_pow_eq_ite, blockSign]
  by_cases he : Even n <;> by_cases he' : Even d <;> by_cases hle : d ≤ n <;>
    simp [Nat.even_mul, he, he', hle, ← not_le]

end ZetaCalculation

open ZetaCalculation

/-- Special value of the product on one inversion-stable unitary multiset. -/
theorem zetaBlock_value (q : ℝ) (X : Multiset ℂ) (n d : ℕ) (hq : 1 < q)
    (hu : ∀ z ∈ X, ‖z‖ = 1) (hi : X.map (·⁻¹) = X) (hn : 0 < n) (hd : 0 < d) :
    ExtendsAtZero (zetaBlock q X n d) (blockSign n d ^ X.count 1) := by
  have h := ExtendsAtZero.prod (Finset.range n)
    (fun i _ => spectral hq hd (2 * (i : ℤ) + 1 - (n : ℤ)) X hu hi)
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow, weight_prod hq,
    one_pow, mul_one, sign_prod hn hd] at h
  exact h

/-- Single-weight and full-block calculations of AGIKMS §7.3. -/
theorem initialZeta : InitialZetaStatement := by
  refine ⟨?_, zetaBlock_value⟩
  intro q a d hq hd
  exact ⟨fun _ hz he => pair hq hd a hz he, minus_one hq hd a, one_value hq hd a⟩

end Langlands.Endoscopy.CoTempered
