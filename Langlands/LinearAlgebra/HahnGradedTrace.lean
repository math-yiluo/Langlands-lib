import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.Analysis.Complex.Basic

/-! # Graded traces with Hahn series coefficients -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra

variable {I V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem degreeRange_isPWO (degree : I → ℝ)
    (hfinite : ∀ r : ℝ, {i | degree i ≤ r}.Finite) : (Set.range degree).IsPWO := by
  rw [Set.isPWO_iff_isWF, Set.IsWF, Set.wellFoundedOn_iff_no_descending_seq]
  intro f hf
  apply Set.infinite_range_of_injective f.injective
  refine ((hfinite (f 0)).image degree).subset ?_
  rintro _ ⟨n, rfl⟩
  obtain ⟨i, hi⟩ := hf n
  have hanti : Antitone f := antitone_iff_forall_lt.mpr fun _ _ hab => (f.map_rel_iff.mpr hab).le
  have hle : degree i ≤ f 0 := hi ▸ hanti (Nat.zero_le n)
  exact ⟨i, hle, hi⟩

variable (degree : I → ℝ) (hfinite : ∀ r : ℝ, {i | degree i ≤ r}.Finite)

/-- The finite set of basis indices of a given degree. -/
def degreeFiber (r : ℝ) : Finset I :=
  ((hfinite r).subset (fun _ hi => (show degree _ = r from hi).le)).toFinset

@[simp]
theorem mem_degreeFiber (r : ℝ) (i : I) :
    i ∈ degreeFiber degree hfinite r ↔ degree i = r :=
  Set.Finite.mem_toFinset _

variable (b : Module.Basis I ℂ V) (q : I → ℂ)

private def traceSeries (M : Module.End ℂ V) : HahnSeries ℝ ℂ where
  coeff r := ∑ i ∈ degreeFiber degree hfinite r, q i * b.repr (M (b i)) i
  isPWO_support' := (degreeRange_isPWO degree hfinite).mono (by
    intro r hr
    by_contra hn
    have he : degreeFiber degree hfinite r = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      exact hn ⟨i, (mem_degreeFiber degree hfinite r i).mp hi⟩
    apply hr
    change (∑ i ∈ degreeFiber degree hfinite r, q i * b.repr (M (b i)) i) = 0
    rw [he, Finset.sum_empty])

/-- The diagonal trace with a multiplier on each basis vector and a Hahn monomial
at its real degree. Every coefficient is a finite sum. -/
def hahnGradedTrace : Module.End ℂ V →ₗ[ℂ] HahnSeries ℝ ℂ where
  toFun := traceSeries degree hfinite b q
  map_add' A M := by
    apply HahnSeries.ext
    funext r
    simp only [traceSeries, HahnSeries.coeff_add, LinearMap.add_apply, map_add, Finsupp.add_apply,
      mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    apply HahnSeries.ext
    funext r
    simp only [traceSeries, HahnSeries.coeff_smul, LinearMap.smul_apply, map_smul,
      Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm (q _) c]

theorem hahnGradedTrace_coeff (M : Module.End ℂ V) (r : ℝ) :
    (hahnGradedTrace degree hfinite b q M).coeff r =
      ∑ i ∈ degreeFiber degree hfinite r, q i * b.repr (M (b i)) i :=
  rfl

private def entry (M : Module.End ℂ V) (i j : I) : ℂ := b.repr (M (b j)) i

private theorem entry_mul_eq_sum (A M : Module.End ℂ V) (i j : I) (s : Finset I)
    (h : ∀ k ∉ s, entry b A i k = 0 ∨ entry b M k j = 0) :
    entry b (A * M) i j = ∑ k ∈ s, entry b A i k * entry b M k j := by
  classical
  let p := (b.repr (M (b j))).support
  have he : entry b (A * M) i j = ∑ k ∈ p, entry b A i k * entry b M k j := by
    change b.repr (A (M (b j))) i = _
    conv_lhs => rw [← b.linearCombination_repr (M (b j))]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [he]
  calc
    _ = ∑ k ∈ p ∪ s, entry b A i k * entry b M k j := by
      refine Finset.sum_subset Finset.subset_union_left fun k _ hk => ?_
      exact mul_eq_zero_of_right _ (Finsupp.notMem_support_iff.mp hk)
    _ = _ := by
      symm
      refine Finset.sum_subset Finset.subset_union_right fun k _ hk => ?_
      exact (mul_eq_zero).mpr (h k hk)

/-- Cyclically moving an operator that shifts degree by `d` and scales the
basis multiplier by `a` multiplies its graded trace by the monomial `a t^d`. -/
theorem hahnGradedTrace_mul (A M : Module.End ℂ V) (d : ℝ) (a : ℂ)
    (hA : ∀ i j, b.repr (A (b j)) i ≠ 0 → degree i = degree j + d ∧ q i = a * q j) :
    hahnGradedTrace degree hfinite b q (A * M) =
      HahnSeries.single d a * hahnGradedTrace degree hfinite b q (M * A) := by
  classical
  apply HahnSeries.ext
  funext r
  rw [HahnSeries.coeff_single_mul, hahnGradedTrace_coeff, hahnGradedTrace_coeff]
  let s := degreeFiber degree hfinite r
  let t := degreeFiber degree hfinite (r - d)
  change (∑ i ∈ s, q i * entry b (A * M) i i) = a * ∑ j ∈ t, q j * entry b (M * A) j j
  have hs (i : I) (hi : i ∈ s) : degree i = r := (mem_degreeFiber degree hfinite r i).mp hi
  have ht (j : I) (hj : j ∈ t) : degree j = r - d :=
    (mem_degreeFiber degree hfinite (r - d) j).mp hj
  have hleft (i : I) (hi : i ∈ s) :
      entry b (A * M) i i = ∑ j ∈ t, entry b A i j * entry b M j i := by
    refine entry_mul_eq_sum b A M i i t (fun j hj => Or.inl ?_)
    by_contra hne
    apply hj
    exact (mem_degreeFiber degree hfinite (r - d) j).mpr
      (by linarith [(hA i j hne).1, hs i hi])
  have hright (j : I) (hj : j ∈ t) :
      entry b (M * A) j j = ∑ i ∈ s, entry b M j i * entry b A i j := by
    refine entry_mul_eq_sum b M A j j s (fun i hi => Or.inr ?_)
    by_contra hne
    apply hi
    exact (mem_degreeFiber degree hfinite r i).mpr
      (by linarith [(hA i j hne).1, ht j hj])
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, q i * (entry b A i j * entry b M j i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hleft i hi, Finset.mul_sum]
    _ = ∑ j ∈ t, ∑ i ∈ s, q i * (entry b A i j * entry b M j i) := Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hright j hj, ← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases he : entry b A i j = 0
      · simp [he]
      · rw [(hA i j he).2, mul_comm (entry b A i j)]

end Langlands.Algebra
