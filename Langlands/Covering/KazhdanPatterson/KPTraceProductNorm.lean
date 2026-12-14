import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Norms of coefficients in finite products of trace identities -/

namespace Langlands.KazhdanPatterson

open Finset
open scoped Classical

private theorem grouped {J I : Type} [Fintype J] [Fintype I] (p : J → I)
    (a : J → ℂ) (b : I → ℂ) :
    ∑ i, (∑ j, if p j = i then a j else 0) * b i = ∑ j, a j * b (p j) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  simp

private theorem local_kernel {I X : Type} [Fintype I] (R : I → X → ℂ) (L : X → ℂ)
    (hn : ∀ a : I → ℂ, (∀ x, ∑ i, a i * R i x = L x) → ∑ i, ‖a i‖ ^ 2 = 1)
    (a : I → ℂ) (ha : ∀ x, ∑ i, a i * R i x = L x)
    (b : I → ℂ) (hb : ∀ x, ∑ i, b i * R i x = 0) (i : I) : b i = 0 := by
  have hp := hn (fun i => a i + b i) (fun x => by simp only [add_mul, sum_add_distrib, ha, hb, add_zero])
  have hm := hn (fun i => a i - b i) (fun x => by simp only [sub_mul, sum_sub_distrib, ha, hb, sub_zero])
  have he := sum_congr (s₁ := univ) rfl (fun j _ => parallelogram_law_with_norm ℂ (a j) (b j))
  rw [sum_add_distrib, hp, hm, ← mul_sum, sum_add_distrib, hn a ha] at he
  have hz : ∑ j, ‖b j‖ ^ 2 = 0 := by linarith
  have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖b j‖)).mp hz i (mem_univ i)
  simpa using this

section Product

variable {V : Type} [Fintype V] {I X : V → Type} [∀ v, Fintype (I v)]
    (R : ∀ v, I v → X v → ℂ) (L : ∀ v, X v → ℂ)

private theorem one_factor (m : (∀ v, I v) → ℂ)
    (h : ∀ x : ∀ v, X v, ∏ v, L v (x v) = ∑ i, m i * ∏ v, R v (i v) (x v))
    (x : ∀ v, X v) (hx : ∀ v, L v (x v) ≠ 0) (v : V) :
    ∃ a : I v → ℂ, ∀ t, ∑ i, a i * R v i t = L v t := by
  let s := univ.erase v
  let d := ∏ w ∈ s, L w (x w)
  have hd : d ≠ 0 := prod_ne_zero_iff.mpr (fun w _ => hx w)
  let b := fun i : ∀ w, I w => m i * ∏ w ∈ s, R w (i w) (x w)
  refine ⟨fun k => ∑ i, if i v = k then b i / d else 0, ?_⟩
  intro t
  rw [grouped (fun i : ∀ w, I w => i v) (fun i => b i / d) (fun k => R v k t)]
  apply mul_left_cancel₀ hd
  rw [mul_sum]
  have hu (w : V) (hw : w ∈ s) : Function.update x v t w = x w :=
    Function.update_of_ne (mem_erase.mp hw).1 _ _
  calc
    _ = ∑ i, m i * ∏ w, R w (i w) (Function.update x v t w) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← prod_erase_mul _ _ (mem_univ v), Function.update_self,
        prod_congr (s₁ := s) rfl (fun w hw => congrArg (R w (i w)) (hu w hw))]
      unfold b
      field_simp
    _ = d * L v t := by
      rw [← h, ← prod_erase_mul _ _ (mem_univ v), Function.update_self]
      exact congrArg (· * L v t) (prod_congr rfl (fun w hw => congrArg (L w) (hu w hw)))

private theorem product_kernel (x₀ : ∀ v, X v)
    (hk : ∀ v (a : I v → ℂ), (∀ x, ∑ i, a i * R v i x = 0) → ∀ i, a i = 0)
    (j : ∀ v, I v) (s : Finset V) (m : (∀ v, I v) → ℂ)
    (h : ∀ x : ∀ v, X v, ∑ i, m i * ∏ v ∈ s, R v (i v) (x v) = 0) :
    ∑ i, m i * ∏ v ∈ s, (if i v = j v then (1 : ℂ) else 0) = 0 := by
  induction s using Finset.induction_on generalizing m with
  | empty => simpa using h x₀
  | @insert v s hvs ih =>
    let b := fun i : ∀ w, I w => if i v = j v then m i else 0
    have hb (x : ∀ w, X w) : ∑ i, b i * ∏ w ∈ s, R w (i w) (x w) = 0 := by
      let a := fun i : ∀ w, I w => m i * ∏ w ∈ s, R w (i w) (x w)
      have hh := hk v (fun k => ∑ i, if i v = k then a i else 0) (by
        intro t
        rw [grouped (fun i : ∀ w, I w => i v) a (fun k => R v k t), ← h (Function.update x v t)]
        refine sum_congr rfl fun i _ => ?_
        rw [prod_insert hvs, Function.update_self, prod_congr (s₁ := s) rfl (fun w hw =>
          congrArg (R w (i w)) (Function.update_of_ne (show w ≠ v from fun e => hvs (e ▸ hw)) t x))]
        unfold a
        ring) (j v)
      simpa only [b, a, ite_mul, zero_mul] using hh
    simpa only [prod_insert hvs, b, ite_mul, one_mul, zero_mul, mul_ite, mul_zero] using ih b hb

end Product

/-- If every expansion of a local trace has norm one, then the coefficients
of a product identity factor exactly, and also have norm one as a family. -/
def KPTraceProductNormStatement : Prop :=
  ∀ {V : Type} [Fintype V] {I X : V → Type} [∀ v, Fintype (I v)]
    (R : ∀ v, I v → X v → ℂ) (L : ∀ v, X v → ℂ) (m : (∀ v, I v) → ℂ),
    (∀ v, ∃ t, L v t ≠ 0) →
    (∀ v (a : I v → ℂ), (∀ x, ∑ i, a i * R v i x = L v x) → ∑ i, ‖a i‖ ^ 2 = 1) →
    (∀ x : ∀ v, X v, ∏ v, L v (x v) = ∑ i, m i * ∏ v, R v (i v) (x v)) →
    (∑ i, ‖m i‖ ^ 2 = 1) ∧ ∃ c : ∀ v, I v → ℂ,
      (∀ v x, ∑ i, c v i * R v i x = L v x) ∧ (∀ v, ∑ i, ‖c v i‖ ^ 2 = 1) ∧
      ∀ i, m i = ∏ v, c v (i v)

theorem kpTraceProductNorm : KPTraceProductNormStatement := by
  intro V _ I X _ R L m hn hnorm h
  choose x₀ hx using hn
  choose c hc using one_factor R L m h x₀ hx
  have hk (v : V) := local_kernel (R v) (L v) (hnorm v) (c v) (hc v)
  have hcn (v : V) := hnorm v (c v) (hc v)
  let d := fun i : ∀ v, I v => m i - ∏ v, c v (i v)
  have hd (x : ∀ v, X v) : ∑ i, d i * ∏ v, R v (i v) (x v) = 0 := by
    simp only [d, sub_mul, sum_sub_distrib, ← h, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun v i => c v i * R v i (x v))]
    simp only [hc, sub_self]
  have he (j : ∀ v, I v) : m j = ∏ v, c v (j v) := by
    have hz := product_kernel R x₀ hk j univ d hd
    rw [sum_eq_single j] at hz
    · simpa [d, sub_eq_zero] using hz
    · intro i _ hij
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hij
      rw [prod_eq_zero (mem_univ v) (ite_eq_right hv), mul_zero]
    · simp
  refine ⟨?_, c, hc, hcn, he⟩
  simp_rw [he, norm_prod, ← prod_pow]
  rw [← Fintype.prod_sum (fun v i => ‖c v i‖ ^ 2)]
  simp [hcn]

private theorem norm_bound {I : Type} [Fintype I] (c : I → ℂ) (h : ∑ i, ‖c i‖ ^ 2 = 1) (i : I) :
    ‖c i‖ ≤ 1 := by
  have hl := single_le_sum (f := fun j => ‖c j‖ ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  rw [h] at hl
  nlinarith

private theorem norm_support {I : Type} [Fintype I] (c : I → ℂ) (h : ∑ i, ‖c i‖ ^ 2 = 1)
    (i : I) (hi : ‖c i‖ = 1) (j : I) (hj : j ≠ i) : c j = 0 := by
  have hl := sum_le_sum_of_subset_of_nonneg (subset_univ ({i, j} : Finset I))
    (f := fun k => ‖c k‖ ^ 2) (fun _ _ _ => sq_nonneg _)
  rw [h, sum_pair hj.symm, hi] at hl
  exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖c j‖])

/-- Natural multiplicities leave one global tuple, with local phases of product one. -/
theorem kpTraceProductIsolation {V : Type} [Fintype V] {I X : V → Type} [∀ v, Fintype (I v)]
    (R : ∀ v, I v → X v → ℂ) (L : ∀ v, X v → ℂ) (m : (∀ v, I v) → ℕ)
    (hn : ∀ v, ∃ t, L v t ≠ 0)
    (hnorm : ∀ v (a : I v → ℂ), (∀ x, ∑ i, a i * R v i x = L v x) → ∑ i, ‖a i‖ ^ 2 = 1)
    (h : ∀ x : ∀ v, X v, ∏ v, L v (x v) = ∑ i, (m i : ℂ) * ∏ v, R v (i v) (x v)) :
    ∃ i : ∀ v, I v, m i = 1 ∧ (∀ j, j ≠ i → m j = 0) ∧
      ∃ z : V → ℂ, (∏ v, z v) = 1 ∧ (∀ v, ‖z v‖ = 1) ∧ ∀ v x, z v * R v (i v) x = L v x := by
  obtain ⟨hm, c, hc, hcn, he⟩ := kpTraceProductNorm R L (fun i => (m i : ℂ)) hn hnorm h
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! hz
    simp [hz] at hm
  have hb := norm_bound _ hm i
  rw [Complex.norm_natCast] at hb
  have hi' : m i = 1 := le_antisymm (by exact_mod_cast hb) (Nat.one_le_iff_ne_zero.mpr hi)
  have hui : ‖(m i : ℂ)‖ = 1 := by simp [hi']
  have hp : ∏ v, c v (i v) = 1 := by rw [← he, hi', Nat.cast_one]
  have hunit (v : V) : ‖c v (i v)‖ = 1 := by
    refine le_antisymm (norm_bound _ (hcn v) _) ?_
    have hp' := congrArg norm hp
    rw [norm_prod, norm_one, ← mul_prod_erase _ _ (mem_univ v)] at hp'
    exact hp' ▸ mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀
      (fun _ _ => norm_nonneg _) (fun w _ => norm_bound _ (hcn w) _))
  refine ⟨i, hi', ?_, fun v => c v (i v), hp, hunit, ?_⟩
  · intro j hj
    exact_mod_cast norm_support _ hm i hui j hj
  · intro v x
    rw [← hc v x, sum_eq_single (i v)]
    · intro k _ hk
      rw [norm_support _ (hcn v) _ (hunit v) k hk, zero_mul]
    · simp

end Langlands.KazhdanPatterson
