import Langlands.Endoscopy.CoTempered.InitialMonodromy
import Langlands.Endoscopy.CoTempered.InitialSegmentsProof
import Langlands.Endoscopy.CoTempered.SegmentZetaProof

/-! # Cancellation for all initial blocks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Filter
open scoped _root_.Topology

universe u
namespace InitialCalculation

variable {q : ℝ} {W : Type u}

private theorem replace_aux (R T z Y : ℂ) (y : ℕ) (hY : Y ≠ 0) :
    ((1 - z * T) / (1 - z * T / R ^ 2)) *
        ((-(R*T*z)) ^ (2*y) * (1 - z * T / Y ^ 2) / (1 - z * T / (Y ^ 2 * R ^ 2))) =
      ((-(R*T*(z/Y))) ^ y * (1 - z/Y * T / Y) / (1 - z/Y * T / (Y * R ^ 2))) *
      ((-(R*T*(z*Y))) ^ y * (1 - z*Y * T / Y) / (1 - z*Y * T / (Y * R ^ 2))) := by
  have hp : (-(R*T*(z/Y))) ^ y * (-(R*T*(z*Y))) ^ y = (-(R*T*z)) ^ (2*y) := by
    rw [← mul_pow, pow_mul]
    congr 1
    field_simp
  rw [show z / Y * T / Y = z * T / Y ^ 2 by field_simp,
    show z * Y * T / Y = z * T by field_simp,
    show z / Y * T / (Y * R ^ 2) = z * T / (Y ^ 2 * R ^ 2) by
      rw [← div_div, ← div_div]; congr 1; field_simp,
    show z * Y * T / (Y * R ^ 2) = z * T / R ^ 2 by rw [← div_div]; congr 1; field_simp, ← hp]
  ring

theorem blockTerm_replace (hq : 1 < q) (z : ℂ) (y : ℕ) (s : ℂ) :
    let R := (Real.sqrt q : ℂ)
    blockTerm q z 1 s * blockTerm q z (2*y+1) s =
      blockTerm q (z / R ^ y) (y+1) s * blockTerm q (z * R ^ y) (y+1) s := by
  have hr : (Real.sqrt q : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (lt_trans zero_lt_one hq)).ne'
  simp only [blockTerm, Nat.sub_self, Nat.add_sub_cancel, pow_zero, one_mul, div_one,
    show 2*y+1+1 = 2*y+2 by omega, show y+1+1 = y+2 by omega,
    pow_add _ (2*y) 2, pow_add _ y 2, show (Real.sqrt q : ℂ) ^ (2*y) =
      ((Real.sqrt q : ℂ) ^ y) ^ 2 by rw [mul_comm 2 y, pow_mul]]
  exact replace_aux _ _ _ _ y (pow_ne_zero y hr)

theorem initialBlock_replace (hq : 1 < q) (X : Multiset ℂ) (n y : ℕ) (s : ℂ) :
    initialBlock q X n 0 1 s * initialBlock q X n 0 (2*y+1) s =
      initialBlock q X n y (y+1) s * initialBlock q X n (-(y : ℤ)) (y+1) s := by
  have hr : (Real.sqrt q : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (lt_trans zero_lt_one hq)).ne'
  unfold initialBlock
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => ?_)
  simp only [add_zero, neg_add, neg_neg, zpow_add₀ hr, zpow_neg, zpow_natCast, ← mul_assoc]
  simpa only [zpow_neg, div_eq_mul_inv] using
    blockTerm_replace hq (z * (Real.sqrt q : ℂ) ^ (-(2 * (i : ℤ) + 1 - (n : ℤ)))) y s

private theorem sum_replace (hq : 1 < q) (Z : W → Multiset ℂ) (n : ℕ) (s : ℂ) (Y : W → ℕ)
    (A : Finset W) :
    initialDenominator q Z n (∑ b ∈ A, shiftedPair b (Y b)) s =
      initialDenominator q Z n ((∑ b ∈ A, removedPair b (Y b)).map zeroTwist) s := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [initialDenominator]
  | @insert b A hb ih =>
    unfold initialDenominator at *
    simp only [Finset.sum_insert hb, Multiset.map_add, Multiset.prod_add, ih]
    congr 1
    simpa [shiftedPair, removedPair, zeroTwist] using (initialBlock_replace hq (Z b) n (Y b) s).symm

theorem denominator_eq [DecidableEq W] (hq : 1 < q) (Z : W → Multiset ℂ) (n : ℕ)
    {φ : Multiset (W × ℕ)} {A : Finset W}
    (hp : ∀ b d, (b, 1) ∈ φ → (b, d) ∈ φ → Odd d) (hA : A ⊆ initialEven φ) (s : ℂ) :
    initialDenominator q Z n (initialTwists φ A) s =
      initialDenominator q Z n (φ.map zeroTwist) s := by
  have h := sum_replace hq Z n s (initialY φ) A
  unfold initialDenominator at *
  conv_rhs => rw [← initialRest_add hp A hA]
  rw [initialTwists, Multiset.map_add, Multiset.prod_add, h, Multiset.map_add zeroTwist,
    Multiset.map_add, Multiset.prod_add]

private theorem prod_quotient (X : Multiset W) (f g k : W → ℂ → ℂ)
    (h : ∀ x ∈ X, ∀ᶠ s : ℂ in 𝓝[≠] 0, g x s ≠ 0 ∧ f x s / g x s = k x s) :
    ∀ᶠ s : ℂ in 𝓝[≠] 0, (X.map fun x => g x s).prod ≠ 0 ∧
      (X.map fun x => f x s).prod / (X.map fun x => g x s).prod = (X.map fun x => k x s).prod := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons x X ih =>
    filter_upwards [h x (Multiset.mem_cons_self _ _), ih (fun y hy => h y
      (Multiset.mem_cons_of_mem hy))] with s hx hX
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨mul_ne_zero hx.1 hX.1, ?_⟩
    rw [← div_mul_div_comm, hx.2, hX.2]

theorem string_quotient (hq : 1 < q) (X : Multiset ℂ) (n d : ℕ)
    (hd : 0 < d) (hX : ∀ z ∈ X, z ≠ 0) :
    ∀ᶠ s : ℂ in 𝓝[≠] 0, initialBlock q X n 0 d s ≠ 0 ∧
      initialString q X n d s / initialBlock q X n 0 d s = zetaBlock q X n d s := by
  let R := (Real.sqrt q : ℂ)
  let a (i : ℕ) := 2 * (i : ℤ) + 1 - (n : ℤ)
  let f (i : ℕ) (z s : ℂ) := ∏ j ∈ Finset.range d,
    blockTerm q (z * R ^ (-(a i + (2 * (j : ℤ) + 1 - (d : ℤ))))) 1 s
  let g (i : ℕ) (z : ℂ) := blockTerm q (z * R ^ (-(a i))) d
  let k (i : ℕ) (z : ℂ) := rawZetaTerm q z (a i) d
  have h (i : ℕ) := prod_quotient X (f i) (g i) (k i)
    (fun z hz => segmentZeta q z (a i) d hq (hX z hz) hd)
  filter_upwards [(eventually_all_finset (Finset.range n)).mpr (fun i _ => h i)] with s hs
  simp only [initialBlock, initialString, add_zero, ← rawZetaTerm_product]
  refine ⟨Finset.prod_ne_zero_iff.mpr fun i hi => (hs i hi).1, ?_⟩
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i hi => (hs i hi).2

end InitialCalculation

open InitialCalculation

theorem initialMonodromy : InitialMonodromyStatement.{u} := by
  intro W _ φ A q Z n hq hp hA hφ
  have he := denominator_eq hq Z n hp hA
  refine ⟨he, ?_⟩
  have h := prod_quotient φ (fun t => initialString q (Z t.1) n t.2)
    (fun t => initialBlock q (Z t.1) n 0 t.2) (fun t => zetaBlock q (Z t.1) n t.2)
    (fun t ht => string_quotient hq _ _ _ (hφ t ht).1 (hφ t ht).2)
  filter_upwards [h] with s hs
  rw [he, initialNumerator, initialDenominator, Multiset.map_map]
  exact hs

end Langlands.Endoscopy.CoTempered
