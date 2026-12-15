import Langlands.Endoscopy.ScalarComparisonStatement

/-! # Recovering individual labels from a character expansion -/

namespace Langlands.Endoscopy.ScalarComparison

universe u v w z

private theorem groupByClass {S : Type u} [Fintype S] [DecidableEq S]
    {Test : Type v} {I : Type w} [Fintype I]
    (Θ : S → Test → ℂ) (p : I → S) (e : I → ℂ) :
    ∑ i, e i • Θ (p i) = ∑ s, (∑ i : {i // p i = s}, e i) • Θ s := by
  rw [← Fintype.sum_fiberwise p (fun i => e i • Θ (p i))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [i.property]

/-- If a sum of unit complex numbers equals the same number of copies of a
unit scalar, every summand equals that scalar. -/
private theorem eq_of_unit_sum {A : Type w} [Fintype A] (e : A → ℂ) (c : ℂ)
    (he : ∀ i, ‖e i‖ = 1) (hc : ‖c‖ = 1) (hs : ∑ i, e i = ∑ _ : A, c) :
    ∀ i, e i = c := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hc ▸ one_ne_zero)
  have hn (i : A) : ‖e i / c‖ = 1 := by rw [norm_div, he, hc, div_one]
  have hsum : ∑ i, e i / c = ∑ _ : A, (1 : ℂ) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, hs]
    simp only [Finset.sum_mul, mul_inv_cancel₀ hc0]
  have hre : ∑ i, (e i / c).re = ∑ _ : A, (1 : ℝ) := by
    simpa only [Complex.re_sum, Complex.one_re] using congrArg Complex.re hsum
  have hle (i : A) (_ : i ∈ Finset.univ) : (e i / c).re ≤ 1 :=
    (Complex.re_le_norm _).trans_eq (hn i)
  intro i
  have hi := (Finset.sum_eq_sum_iff_of_le hle).mp hre i (Finset.mem_univ _)
  apply (div_eq_one_iff_eq hc0).mp
  exact Complex.ext hi (Complex.abs_re_eq_norm.mp (by rw [hi, abs_one, hn]))

/-- The finite coefficient comparison in AGIKMS, Lemma 1.10.2. -/
theorem scalarComparison : ScalarComparisonStatement.{u, v, w, z} := by
  classical
  intro S _ Test I _ J _ d hd Θ hΘ p q hcard e he c hc
  have hcount (s : S) : (∑ j : {j // q j = s}, (c ∘ q) j) = ∑ _ : {i // p i = s}, c s := by
    calc
      _ = ∑ _ : {j // q j = s}, c s :=
        Finset.sum_congr rfl fun j _ => congrArg c j.property
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  unfold expansion
  rw [groupByClass Θ p, groupByClass Θ q]
  simp_rw [hcount]
  constructor
  · intro h i
    have hcoeff := Fintype.linearIndependent_iffₛ.mp hΘ
      (fun s => ∑ k : {k // p k = s}, e k) (fun s => ∑ _ : {k // p k = s}, c s)
      (smul_right_injective (Test → ℂ) hd h)
    refine eq_of_unit_sum (fun k : {k // p k = p i} => e k) (c (p i)) ?_ (hc i)
      (hcoeff (p i)) ⟨i, rfl⟩
    intro k
    rcases he k with hk | hk <;> simp [hk]
  · intro h
    apply congrArg (fun x : Test → ℂ => d • x)
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsum : (∑ i : {i // p i = s}, e i) = ∑ _ : {i // p i = s}, c s :=
      Finset.sum_congr rfl fun i _ => (h i).trans (congrArg c i.property)
    rw [hsum]

end Langlands.Endoscopy.ScalarComparison
