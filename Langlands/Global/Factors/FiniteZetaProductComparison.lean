import Langlands.Global.Factors.FiniteComparisonProof
import Langlands.Global.RankinSelberg.EqualSemilocalReduction

/-! # Cancellation of common factors from two zeta functional equations -/

noncomputable section

open Filter Topology
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Global.FunctionalEquationComparison

open Langlands.RankinSelberg
open Langlands.Global.RankinSelbergGlobal.EqualSemilocalReduction

universe u

/-- The product of finitely many local rational zeta values. -/
def finiteZetaProduct {ι : Type u} (S : Finset ι) (q : ι → ℕ) (R : ι → RatFunc ℂ) (s : ℂ) : ℂ :=
  ∏ i ∈ S, (R i).eval (RingHom.id ℂ) (spectralPoint (q i) s)

/-- The two completed equations with common outer factors imply proportionality of the
finite quotients. The local rational continuations are evaluated on a sufficiently large
real ray after cross-multiplication and cancellation of the common outer factors. -/
def FiniteZetaProductComparisonStatement : Prop :=
  ∀ (ι : Type u) (S : Finset ι) (q : ι → ℕ) (R R' R₁ R₁' : ι → RatFunc ℂ)
    (L L' : ℂ → ℂ) (a b : ℂ),
    (∀ i ∈ S, 1 < q i) → (∀ i ∈ S, R i ≠ 0 ∧ R₁ i ≠ 0) →
    NonzeroMeromorphic L' → a ≠ 0 → b ≠ 0 →
    MeromorphicEq (fun s => L s * finiteZetaProduct S q R s)
      (fun s => a * L' s * finiteZetaProduct S q R' (1 - s)) →
    MeromorphicEq (fun s => L s * finiteZetaProduct S q R₁ s)
      (fun s => b * L' s * finiteZetaProduct S q R₁' (1 - s)) →
    ∀ᶠ t : ℝ in Filter.atTop,
      (∏ i ∈ S, (R' i).eval (RingHom.id ℂ) (spectralPoint (q i) (1 - (t : ℂ))) /
        (R i).eval (RingHom.id ℂ) (spectralPoint (q i) t)) =
      (b / a) * (∏ i ∈ S, (R₁' i).eval (RingHom.id ℂ) (spectralPoint (q i) (1 - (t : ℂ))) /
        (R₁ i).eval (RingHom.id ℂ) (spectralPoint (q i) t))

private theorem analyticAt_finiteZetaProduct {ι : Type u}
    (S : Finset ι) (q : ι → ℕ) (R : ι → RatFunc ℂ) (z : ℂ) (hq : ∀ i ∈ S, 0 < q i)
    (hreg : ∀ i ∈ S, (R i).denom.eval (spectralPoint (q i) z) ≠ 0) :
    AnalyticAt ℂ (finiteZetaProduct S q R) z := by
  refine S.analyticAt_fun_prod (fun i hi => ?_)
  simp_rw [ratEval_eq_div]
  exact (analyticAt_polynomial_spectralPoint (hq i hi) (R i).num z).div
    (analyticAt_polynomial_spectralPoint (hq i hi) (R i).denom z) (hreg i hi)

private theorem eventually_ne_zero_of_finite_zeros {f : ℝ → ℂ}
    (h : {t : ℝ | f t = 0}.Finite) : ∀ᶠ t : ℝ in Filter.atTop, f t ≠ 0 := by
  obtain ⟨a, ha⟩ := h.bddAbove
  filter_upwards [Filter.eventually_gt_atTop a] with t ht ht0
  exact (not_le_of_gt ht) (ha ht0)

/-- Cross-multiply on punctured germs, then specialize at regular real points. -/
theorem finiteZetaProductComparison : FiniteZetaProductComparisonStatement.{u} := by
  intro ι S q R R' R₁ R₁' L L' a b hq hR hL' ha _ hfe hfe₁
  let P := finiteZetaProduct S q R
  let Q : ℂ → ℂ := fun s => finiteZetaProduct S q R' (1 - s)
  let P₁ := finiteZetaProduct S q R₁
  let Q₁ : ℂ → ℂ := fun s => finiteZetaProduct S q R₁' (1 - s)
  have hcross : MeromorphicEq (fun s => a * Q s * P₁ s) (fun s => b * Q₁ s * P s) := by
    intro z
    filter_upwards [hfe z, hfe₁ z, hL'.eventually_ne_zero z] with s h h₁ hs
    change L s * P s = a * L' s * Q s at h
    change L s * P₁ s = b * L' s * Q₁ s at h₁
    apply mul_left_cancel₀ hs
    calc
      _ = (a * L' s * Q s) * P₁ s := by ring
      _ = (L s * P s) * P₁ s := by rw [← h]
      _ = (L s * P₁ s) * P s := by ring
      _ = (b * L' s * Q₁ s) * P s := by rw [h₁]
      _ = _ := by ring
  have hdirect (p : ι → Polynomial ℂ) (hp : ∀ i ∈ S, p i ≠ 0) :
      ∀ᶠ t : ℝ in Filter.atTop, ∀ i ∈ S, (p i).eval (spectralPoint (q i) t) ≠ 0 :=
    (Filter.eventually_all_finset S).mpr fun i hi =>
      eventually_ne_zero_of_finite_zeros (finite_spectralPoint_roots (hq i hi) (hp i hi))
  have hdual (p : ι → Polynomial ℂ) (hp : ∀ i ∈ S, p i ≠ 0) :
      ∀ᶠ t : ℝ in Filter.atTop, ∀ i ∈ S, (p i).eval (spectralPoint (q i) (1 - (t : ℂ))) ≠ 0 :=
    (Filter.eventually_all_finset S).mpr fun i hi =>
      eventually_ne_zero_of_finite_zeros (finite_reflected_spectralPoint_roots (hq i hi) (hp i hi))
  filter_upwards [hdirect (fun i => (R i).denom) (fun i _ => RatFunc.denom_ne_zero (R i)),
    hdirect (fun i => (R₁ i).denom) (fun i _ => RatFunc.denom_ne_zero (R₁ i)),
    hdual (fun i => (R' i).denom) (fun i _ => RatFunc.denom_ne_zero (R' i)),
    hdual (fun i => (R₁' i).denom) (fun i _ => RatFunc.denom_ne_zero (R₁' i)),
    hdirect (fun i => (R i).num) (fun i hi => RatFunc.num_ne_zero (hR i hi).1),
    hdirect (fun i => (R₁ i).num) (fun i hi => RatFunc.num_ne_zero (hR i hi).2)]
    with t hd hd₁ hd' hd₁' hn hn₁
  have hq₀ : ∀ i ∈ S, 0 < q i := fun i hi => (Nat.zero_lt_one.trans (hq i hi))
  have hp := analyticAt_finiteZetaProduct S q R (t : ℂ) hq₀ hd
  have hp₁ := analyticAt_finiteZetaProduct S q R₁ (t : ℂ) hq₀ hd₁
  have hreflect : AnalyticAt ℂ (fun s : ℂ => 1 - s) (t : ℂ) := analyticAt_const.sub analyticAt_id
  have hq' := (analyticAt_finiteZetaProduct S q R' (1 - (t : ℂ)) hq₀ hd').comp hreflect
  have hq₁' := (analyticAt_finiteZetaProduct S q R₁' (1 - (t : ℂ)) hq₀ hd₁').comp hreflect
  have hleft : ContinuousAt (fun s => a * Q s * P₁ s) (t : ℂ) :=
    (analyticAt_const.mul hq').mul hp₁ |>.continuousAt
  have hright : ContinuousAt (fun s => b * Q₁ s * P s) (t : ℂ) :=
    (analyticAt_const.mul hq₁').mul hp |>.continuousAt
  have ht := tendsto_nhds_unique_of_eventuallyEq
    (hleft.tendsto.mono_left nhdsWithin_le_nhds) (hright.tendsto.mono_left nhdsWithin_le_nhds)
    (hcross (t : ℂ))
  have hp₀ : P t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => by
    rw [ratEval_eq_div]
    exact div_ne_zero (hn i hi) (hd i hi)
  have hp₁₀ : P₁ t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => by
    rw [ratEval_eq_div]
    exact div_ne_zero (hn₁ i hi) (hd₁ i hi)
  simp only [Finset.prod_div_distrib]
  change Q t / P t = (b / a) * (Q₁ t / P₁ t)
  rw [← mul_div_assoc]
  apply (div_eq_div_iff hp₀ hp₁₀).mpr
  apply mul_left_cancel₀ ha
  have hab : a * (b / a) = b := by rw [mul_comm, div_mul_cancel₀ _ ha]
  calc
    _ = a * Q t * P₁ t := by ring
    _ = b * Q₁ t * P t := ht
    _ = (a * (b / a)) * Q₁ t * P t := by rw [hab]
    _ = _ := by ring

end Langlands.Global.FunctionalEquationComparison
