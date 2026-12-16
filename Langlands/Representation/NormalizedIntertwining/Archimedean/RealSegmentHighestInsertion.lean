import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentHighestStep
import Mathlib.Data.Finset.Max

/-! # Highest weight lifts and exterior multiplication -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.HighestStep
open Finset

variable {n : ℕ} {W V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
  (E : Fin n → Fin n → Module.End ℂ W) (F : Fin n → Fin n → Module.End ℂ V)
  (M : Fin n → W →ₗ[ℂ] V)

/-- Equivariance of the map taking $e_i \otimes x$ to $M_i x$. -/
def Insertion : Prop :=
  ∀ (a b i : Fin n) (x : W), F a b (M i x) = M i (E a b x) + if b = i then M a x else 0

def insertStep (μ : Fin n → ℂ) (k : Fin n) (x : W) : V :=
  ∑ i, M i (step E μ k x i)

variable {E F M} {μ : Fin n → ℂ} {k : Fin n} {x : W}

theorem highest_insertStep (ha : MatrixAction E) (hm : Insertion E F M) (hx : Highest E μ x)
    (hn : ∀ i < k, gap μ k i ≠ 0) :
    Highest F (fun a => μ a + if a = k then 1 else 0) (insertStep E M μ k x) := by
  obtain ⟨_,hy⟩ := realSegmentHighestStep n W E μ k x ha hx hn
  constructor
  · intro a
    rw [insertStep,map_sum,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hm,(hy i).1,map_smul]
    by_cases h : a = i
    · subst i; simp [sub_smul]
    · simp [h]
  · intro a b hab
    rw [insertStep,map_sum]
    simp_rw [hm a b]
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ b)]
    have he (i : Fin n) : M i (E a b (step E μ k x i)) =
        if a = i then -M i (step E μ k x b) else 0 := by
      rw [(hy i).2 a b hab]; split <;> simp
    simp_rw [he]
    rw [sum_ite_eq,ite_eq_left (mem_univ a),neg_add_cancel]

/-- Projection of the lower triangular recursion requires equivariance only for
strictly lower triangular matrices. -/
theorem step_map (P : W →ₗ[ℂ] V) (hp : ∀ a b, b < a → ∀ w, P (E a b w) = F a b (P w))
    (μ : Fin n → ℂ) (k i : Fin n) (x : W) : P (step E μ k x i) = step F μ k (P x) i := by
  induction i using (measure (fun i : Fin n => n - i.val)).wf.induction with
  | h i ih =>
    by_cases hi : i < k
    · rw [step_eq hi,step_eq hi,map_smul,map_sum]
      congr 1
      refine sum_congr rfl fun l hl => ?_
      have hil := mem_Ioi.mp hl
      rw [hp l i hil,ih l (by change n - l.val < n - i.val; omega)]
    · conv_lhs => rw [step,ite_eq_right hi]
      conv_rhs => rw [step,ite_eq_right hi]
      split <;> simp

private theorem zero_lower {i : Fin n} (ha : MatrixAction E) (hx : ∀ l, i < l → E l i x = 0)
    (μ : Fin n → ℂ) (k j : Fin n) (hj : i < j) :
    ∀ l, i < l → E l i (step E μ k x j) = 0 := by
  induction j using (measure (fun j : Fin n => n - j.val)).wf.induction with
  | h j ih =>
    intro l hl
    by_cases h : j < k
    · rw [step_eq h,map_smul,map_sum,sum_eq_zero,smul_zero]
      intro r hr
      have hr' := mem_Ioi.mp hr
      have hh := ih r (by change n - r.val < n - j.val; omega) (hj.trans hr')
      rw [ha,hh l hl,hh r (hj.trans hr'),ite_eq_right (hj.trans hr').ne,map_zero]
      simp
    · rw [step,ite_eq_right h]; split <;> simp [hx l hl]

private theorem zero_insert {i : Fin n} (hm : Insertion E F M) (hx : M i x = 0)
    (μ : Fin n → ℂ) (k j : Fin n) (hj : i < j) : M i (step E μ k x j) = 0 := by
  induction j using (measure (fun j : Fin n => n - j.val)).wf.induction with
  | h j ih =>
    by_cases h : j < k
    · rw [step_eq h,map_smul,map_sum,sum_eq_zero,smul_zero]
      intro r hr
      have he := hm r j i (step E μ k x r)
      have hr' := mem_Ioi.mp hr
      rw [ih r (by change n - r.val < n - j.val; omega) (hj.trans (mem_Ioi.mp hr)),
        map_zero,ite_eq_right hj.ne',add_zero] at he
      exact he.symm
    · rw [step,ite_eq_right h]; split <;> simp [hx]

private theorem inserted_term (ha : MatrixAction E) (hm : Insertion E F M)
    (i : Fin n) (hi : i < k) (hx : M i x = 0 ∨ ∀ l, i < l → E l i x = 0) :
    M i (step E μ k x i) = 0 ∨ M i (step E μ k x i) =
      (gap μ k i)⁻¹ • ∑ l ∈ Ioi i, M l (step E μ k x l) := by
  rw [step_eq hi,map_smul,map_sum]
  rcases hx with hx|hx
  · right
    rw [neg_smul,← smul_neg,← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    have he := hm l i i (step E μ k x l)
    rw [zero_insert hm hx μ k l (mem_Ioi.mp hl),map_zero,ite_eq_left rfl] at he
    rw [eq_neg_of_add_eq_zero_left he.symm,neg_neg]
  · left
    rw [sum_eq_zero,smul_zero]
    intro l hl
    rw [zero_lower ha hx μ k l (mem_Ioi.mp hl) l (mem_Ioi.mp hl),map_zero]

private theorem sum_recursion (v : Fin n → V) (k : Fin n) (d : Fin n → ℂ)
    (hn : ∀ i < k, d i ≠ 0) (hn' : ∀ i < k, d i + 1 ≠ 0)
    (hz : ∀ i, k < i → v i = 0)
    (hs : ∀ i < k, v i = 0 ∨ v i = (d i)⁻¹ • ∑ l ∈ Ioi i, v l)
    (S : Finset (Fin n)) (hk : k ∈ S) (hu : ∀ i ∈ S, Ioi i ⊆ S) :
    ∃ c : ℂ, c ≠ 0 ∧ ∑ i ∈ S, v i = c • v k := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let i := S.min' ⟨k,hk⟩
    have hi : i ∈ S := min'_mem _ _
    have hle (j : Fin n) (hj : j ∈ S) : i ≤ j := min'_le _ _ hj
    have hS : S.erase i = Ioi i := by
      ext j
      rw [mem_erase,mem_Ioi]
      exact ⟨fun h => (hle _ h.2).lt_of_ne h.1.symm,fun h => ⟨h.ne',hu i hi (mem_Ioi.mpr h)⟩⟩
    rw [← add_sum_erase S v hi,hS]
    rcases (hle k hk).eq_or_lt with he|he
    · rw [he,sum_eq_zero (fun j hj => hz j (mem_Ioi.mp hj)),add_zero]
      exact ⟨1,one_ne_zero,(one_smul _ _).symm⟩
    have hsub : Ioi i ⊂ S := hS ▸ erase_ssubset hi
    obtain ⟨c,hc,hv⟩ := ih (Ioi i) hsub (mem_Ioi.mpr he)
      (fun j hj l hl => mem_Ioi.mpr ((mem_Ioi.mp hj).trans (mem_Ioi.mp hl)))
    rcases hs i he with h|h
    · rw [h,zero_add]; exact ⟨c,hc,hv⟩
    · have hne : (d i)⁻¹ + 1 ≠ 0 := by
        intro hh
        have h' := congrArg (fun z => d i * z) hh
        simp only [mul_add,mul_inv_cancel₀ (hn i he),mul_one,mul_zero] at h'
        exact hn' i he ((add_comm _ _).trans h')
      rw [h,hv,smul_smul]
      refine ⟨((d i)⁻¹ + 1) * c,mul_ne_zero hne hc,?_⟩
      rw [add_mul,one_mul,add_smul]

/-- An insertion into an exterior monomial either repeats a coordinate or
all lowering operators out of that coordinate vanish. Under this dichotomy
the lift has a nonzero scalar multiple of the naive insertion. -/
def RealSegmentHighestInsertion : Prop :=
  ∀ (n : ℕ) (W V : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (E : Fin n → Fin n → Module.End ℂ W) (F : Fin n → Fin n → Module.End ℂ V)
    (M : Fin n → W →ₗ[ℂ] V) (μ : Fin n → ℂ) (k : Fin n) (x : W),
    MatrixAction E → Insertion E F M → (∀ i < k, gap μ k i ≠ 0) →
    (∀ i < k, gap μ k i + 1 ≠ 0) → (∀ i < k, M i x = 0 ∨ ∀ l, i < l → E l i x = 0) →
    ∃ c : ℂ, c ≠ 0 ∧ insertStep E M μ k x = c • M k x

theorem realSegmentHighestInsertion : RealSegmentHighestInsertion := by
  intro n W V _ _ _ _ E F M μ k x ha hm hn hn' hx
  have hz (i : Fin n) (hi : k < i) : M i (step E μ k x i) = 0 := by
    rw [step,ite_eq_right hi.ne',ite_eq_right hi.not_gt,map_zero]
  obtain ⟨c,hc,he⟩ := sum_recursion (fun i => M i (step E μ k x i)) k (gap μ k) hn hn' hz
    (fun i hi => inserted_term ha hm i hi (hx i hi)) univ (mem_univ _) (fun _ _ => subset_univ _)
  have hk : step E μ k x k = x := by rw [step,ite_eq_left rfl]
  exact ⟨c,hc,he.trans (by rw [hk])⟩

#check RealSegmentHighestInsertion
end Langlands.NormalizedIntertwining.Archimedean.HighestStep
