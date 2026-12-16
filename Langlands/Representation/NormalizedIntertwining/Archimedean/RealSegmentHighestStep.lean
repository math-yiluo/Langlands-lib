import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Basic.Complex.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Module

/-! # A highest vector in a tensor product with the defining module -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.HighestStep
open Finset

variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  (E : Fin n → Fin n → Module.End ℂ W) (μ : Fin n → ℂ) (k : Fin n)

/-- The bracket relations of the standard matrix units. -/
def MatrixAction : Prop :=
  ∀ (a b i j : Fin n) (x : W), E a b (E i j x) = E i j (E a b x) +
    (if b = i then E a j x else 0) - (if a = j then E i b x else 0)

/-- Highest weight equations for the upper triangular Borel. -/
def Highest (x : W) : Prop :=
  (∀ a, E a a x = μ a • x) ∧ ∀ a b, a < b → E a b x = 0

def gap (i : Fin n) : ℂ := μ i - μ k + (k.val : ℂ) - (i.val : ℂ) - 1

def step (x : W) (i : Fin n) : W :=
  if i = k then x else if i < k then
    -(gap μ k i)⁻¹ • ∑ l ∈ Ioi i, if _h : i < l then E l i (step x l) else 0
  else 0
termination_by n - i.val
decreasing_by omega

variable {E μ k} {x : W} {y : Fin n → W}

theorem step_eq {i : Fin n} (hi : i < k) :
    step E μ k x i = -(gap μ k i)⁻¹ • ∑ l ∈ Ioi i, E l i (step E μ k x l) := by
  rw [step,ite_eq_right hi.ne, ite_eq_left hi]
  congr 1
  exact sum_congr rfl fun l hl => dite_eq_left (mem_Ioi.mp hl)

private theorem step_sum (hn : ∀ i < k, gap μ k i ≠ 0) (i : Fin n) :
    ∑ l ∈ Ioi i, E l i (step E μ k x l) =
      -(gap μ k i + if i = k then 1 else 0) • step E μ k x i := by
  by_cases h : i < k
  · rw [step_eq h, ite_eq_right h.ne,add_zero,smul_smul,neg_mul_neg,mul_inv_cancel₀ (hn i h),one_smul]
  have h0 (j : Fin n) (hj : k < j) : step E μ k x j = 0 := by
    rw [step,ite_eq_right hj.ne',ite_eq_right hj.not_gt]
  rw [sum_eq_zero (fun l hl => by rw [h0 l (lt_of_le_of_lt (le_of_not_gt h) (mem_Ioi.mp hl)),map_zero])]
  rcases (le_of_not_gt h).eq_or_lt with he|he
  · subst i; simp [gap]
  · rw [h0 i he,smul_zero]

private theorem tail_sum {i b : Fin n} (hib : i < b)
    (hs : ∀ j, ∑ l ∈ Ioi j, E l j (y l) = -(gap μ k j + if j = k then 1 else 0) • y j)
    (hd : E b b (y b) = (μ b + (if b = k then 1 else 0) - 1) • y b)
    (hu : ∀ l, i < l → l < b → E l b (y l) = -y b) :
    ∑ l ∈ Ioi i, E l b (y l) = (μ k + (i.val : ℂ) - (k.val : ℂ) + 1) • y b := by
  have hi : Ioi i = Ioo i b ∪ insert b (Ioi b) := by
    ext l; simp only [mem_Ioi,mem_union,mem_Ioo,mem_insert]; omega
  have hdis : Disjoint (Ioo i b) (insert b (Ioi b)) := by
    simp only [disjoint_left,mem_Ioo,mem_insert,mem_Ioi]; intros; omega
  have hcard : ((Ioo i b).card : ℂ) = (b.val : ℂ) - (i.val : ℂ) - 1 := by
    rw [Fin.card_Ioo,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  rw [hi,sum_union hdis,sum_insert (by simp),hs b,hd,
    sum_congr (s₂ := Ioo i b) (g := fun _ => -y b) rfl
      (fun l hl => hu l (mem_Ioo.mp hl).1 (mem_Ioo.mp hl).2), sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ,hcard]
  unfold gap
  module

private theorem upper_sum {i a b : Fin n} (hik : i < k) (hE : MatrixAction E) (hab : a < b)
    (hs : ∀ j, ∑ l ∈ Ioi j, E l j (y l) = -(gap μ k j + if j = k then 1 else 0) • y j)
    (hd : ∀ l, i < l → ∀ r, E r r (y l) =
      (μ r + (if r = k then 1 else 0) - if r = l then 1 else 0) • y l)
    (hu : ∀ l, i < l → ∀ r s, r < s → E r s (y l) = if r = l then -y s else 0) :
    E a b (∑ l ∈ Ioi i, E l i (y l)) = if a = i then gap μ k i • y b else 0 := by
  rw [map_sum]
  simp_rw [hE a b]
  rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq]
  have he : ∑ l ∈ Ioi i, E l i (E a b (y l)) = if i < a then -E a i (y b) else 0 := by
    rw [sum_congr (g := fun l => if a = l then -E l i (y b) else 0) rfl (fun l hl => by
      rw [hu l (mem_Ioi.mp hl) a b hab]; split <;> simp),sum_ite_eq]
    simp only [mem_Ioi]
  simp only [he,mem_Ioi]
  rcases lt_trichotomy i a with h|h|h
  · simp [h,h.trans hab,h.ne']
  · subst a
    have ht := tail_sum hab hs (by simpa using hd b hab b)
      (fun l hl hlb => by simpa using hu l hl l b hlb)
    have hd' := hd b hab i
    rw [ite_eq_right hab.ne,sub_zero] at hd'
    simp only [lt_self_iff_false,ite_false,ite_true,hab,zero_add,ht,hd']
    rw [ite_eq_right hik.ne]; unfold gap; module
  · have h0 : E a i (y b) = 0 ∨ ¬ i < b := by
      by_cases hb : i < b
      · left; simpa [hab.ne] using hu b hb a i h
      · exact Or.inr hb
    rcases h0 with h0|h0 <;> simp [h.ne,h.not_gt,h0]

/-- Highest weight equations for the coordinates of a tensor with the defining module. -/
def StepEquations (E : Fin n → Fin n → Module.End ℂ W) (μ : Fin n → ℂ)
    (k : Fin n) (y : Fin n → W) (i : Fin n) : Prop :=
  (∀ a, E a a (y i) = (μ a + (if a = k then 1 else 0) - if a = i then 1 else 0) • y i) ∧
  ∀ a b, a < b → E a b (y i) = if a = i then -y b else 0

/-- An explicit triangular lift of a highest weight vector by one coordinate. -/
def RealSegmentHighestStep : Prop :=
  ∀ (n : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] (E : Fin n → Fin n → Module.End ℂ W)
    (μ : Fin n → ℂ) (k : Fin n) (x : W), MatrixAction E → Highest E μ x →
    (∀ i < k, gap μ k i ≠ 0) → step E μ k x k = x ∧ ∀ i, StepEquations E μ k (step E μ k x) i

theorem realSegmentHighestStep : RealSegmentHighestStep := by
  intro n W _ _ E μ k x hE hx hn
  have hk : step E μ k x k = x := by rw [step,ite_eq_left rfl]
  have h0 (i : Fin n) (hi : k < i) : step E μ k x i = 0 := by
    rw [step,ite_eq_right hi.ne',ite_eq_right hi.not_gt]
  refine ⟨hk,fun i => ?_⟩
  induction i using (measure (fun i : Fin n => n - i.val)).wf.induction with
  | h i ih =>
    have hp (l : Fin n) (hl : i < l) := ih l (by change n - l.val < n - i.val; omega)
    rcases lt_trichotomy i k with h|rfl|h
    · constructor
      · intro a
        rw [step_eq h,map_smul,map_sum]
        simp only [smul_sum]
        apply sum_congr rfl
        intro l hl
        rw [hE,(hp l (mem_Ioi.mp hl)).1,map_smul]
        by_cases hal : a = l <;> by_cases hai : a = i
        · exact False.elim ((mem_Ioi.mp hl).ne (hai.symm.trans hal))
        · simp only [ite_eq_left hal,ite_eq_right hai]; subst a; module
        · simp only [ite_eq_right hal,ite_eq_left hai]; subst a; module
        · simp only [ite_eq_right hal,ite_eq_right hai]; module
      · intro a b hab
        rw [step_eq h,map_smul,upper_sum h hE hab (step_sum hn)
          (fun l hl => (hp l hl).1) (fun l hl => (hp l hl).2)]
        split
        · rw [smul_smul,neg_mul,inv_mul_cancel₀ (hn i h),neg_one_smul]
        · exact smul_zero _
    · constructor
      · intro a; rw [hk,hx.1,add_sub_cancel_right]
      · intro a b hab; rw [hk,hx.2 a b hab]; split
        · next he => subst a; simp [h0 _ hab]
        · rfl
    · constructor
      · intro a; simp [h0 i h]
      · intro a b hab; rw [h0 i h,map_zero]; split
        · next he => subst a; simp [h0 _ (h.trans hab)]
        · rfl

#check RealSegmentHighestStep
end Langlands.NormalizedIntertwining.Archimedean.HighestStep
