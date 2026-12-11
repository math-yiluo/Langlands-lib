import Langlands.Analysis.FaceExponentialPolynomialTail
import Langlands.Analysis.FaceRayCoefficientExtraction

/-! # Vanishing of neutral polynomial terms in a decaying expansion -/

set_option autoImplicit false

open Filter Polynomial
open scoped BigOperators Topology

namespace Langlands.Analysis

private theorem eq_zero_of_tendsto_finite_neutral_sum {ι : Type*} [Fintype ι]
    (p : ι → ℂ[X]) (z : ι → ℂ) (hinj : Function.Injective z) (hre : ∀ i, (z i).re = 0)
    (hlim : Tendsto (fun t : ℝ => ∑ i, (p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ)))
      atTop (𝓝 0)) :
    ∀ i, p i = 0 := by
  classical
  by_contra! h
  obtain ⟨i, hi⟩ := h
  let S := Finset.univ.filter fun k => p k ≠ 0
  have hS : S.Nonempty := ⟨i, by simp [S, hi]⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image S (fun k => (p k).natDegree) hS
  have hdegree (k : ι) : (p k).natDegree ≤ (p j).natDegree := by
    by_cases hk : p k = 0
    · simp [hk]
    · exact hmax k (by simp [S, hk])
  let r (t : ℝ) := -∑ k, (p k).eval (t : ℂ) * Complex.exp (z k * (t : ℂ))
  obtain ⟨U, w, hw⟩ := faceRayCoefficientExtraction z hinj hre j
  have hl := hw (p j).natDegree p (fun _ => 0) r hdegree (by simpa only [neg_zero] using hlim.neg)
    (Eventually.of_forall fun t => (add_neg_cancel _).symm)
  have hc : (p j).coeff (p j).natDegree = 0 := by
    have hzero : (fun t : ℝ => Complex.exp (-z j * (t : ℂ)) *
        ∑ u : U, w u * ((0 : ℂ) / (↑(t + u.val) : ℂ) ^ (p j).natDegree)) =
        fun _ => 0 := by
      funext t
      simp
    rw [hzero] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  exact (Finset.mem_filter.mp hj).2 (leadingCoeff_eq_zero.mp hc)

/-- In a decaying absolutely convergent exponential polynomial series, a separated
finite family of imaginary exponents has zero coefficient polynomials if all other
active terms have a common strictly negative upper bound on their real parts. -/
def ExponentialPolynomialLeadingVanishingStatement : Prop :=
  ∀ {ι : Type*} (p : ι → ℂ[X]) (z : ι → ℂ) (d : ℕ) (f : ℝ → ℂ)
    {B : Set ι}, B.Finite → Set.InjOn z B → (∀ i ∈ B, (z i).re = 0) →
      ∀ {δ : ℝ}, 0 < δ → (∀ i, p i ≠ 0 → i ∉ B → (z i).re ≤ -δ) →
        (∀ i, (p i).natDegree ≤ d) →
        (∀ᶠ t : ℝ in atTop,
          (Summable fun i => ‖(p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))‖) ∧
          HasSum (fun i => (p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))) (f t)) →
        Tendsto f atTop (𝓝 0) → ∀ i ∈ B, p i = 0

theorem exponentialPolynomialLeadingVanishing : ExponentialPolynomialLeadingVanishingStatement :=
  by
  classical
  intro ι p z d f B hB hinj hre δ hδ hgap hp hs hf i hi
  let _ := hB.fintype
  let rest : Set ι := {k | p k ≠ 0 ∧ k ∉ B}
  have hdis : Disjoint B rest := Set.disjoint_left.mpr fun _ h hrest => hrest.2 h
  let term (t : ℝ) (k : ι) := (p k).eval (t : ℂ) * Complex.exp (z k * (t : ℂ))
  let tail (t : ℝ) := ∑' k : rest, term t k
  obtain ⟨T, hT⟩ := eventually_atTop.mp hs
  have htail : Tendsto tail atTop (𝓝 0) := by
    exact tendsto_tsum_exponentialPolynomialTail (fun k : rest => p k.val) (fun k => z k.val) d T
      hδ (fun k => hp k.val) (fun k => hgap k.val k.property.1 k.property.2)
      (fun k => ((hT (T + (k.val : ℝ)) (by simp)).1).subtype rest)
  have hsum : ∀ᶠ t : ℝ in atTop, f t = (∑ k : B, term t k) + tail t := by
    filter_upwards [eventually_ge_atTop T] with t ht
    have hsupp : Function.support (term t) ⊆ B ∪ rest := by
      intro k hk
      by_cases h : k ∈ B
      · exact Or.inl h
      · exact Or.inr ⟨fun hz => hk (by simp [term, hz]), h⟩
    have hfull := (hT t ht).2
    rw [← hfull.tsum_eq, ← tsum_subtype_eq_of_support_subset hsupp,
      Summable.tsum_union_disjoint hdis (hfull.summable.subtype B) (hfull.summable.subtype rest),
      tsum_fintype]
  have hneutral : Tendsto (fun t : ℝ => ∑ k : B, term t k) atTop (𝓝 0) := by
    apply (show Tendsto (fun t => f t - tail t) atTop (𝓝 0) by simpa using hf.sub htail).congr'
    exact hsum.mono fun t ht => by
      change f t - tail t = ∑ k : B, term t k
      rw [ht, add_sub_cancel_right]
  exact eq_zero_of_tendsto_finite_neutral_sum (fun k : B => p k.val) (fun k => z k.val)
    (fun k l h => Subtype.ext (hinj k.property l.property h)) (fun k => hre k.val k.property)
    hneutral ⟨i, hi⟩

end Langlands.Analysis
