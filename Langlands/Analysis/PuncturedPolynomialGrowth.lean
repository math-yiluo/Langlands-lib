import Langlands.Analysis.EntirePolynomialGrowth
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Polynomial growth on the complement of a finite subset of the complex line -/

noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace Langlands.Analysis

private theorem exists_entire_extension_of_finite_punctures {S : Set ℂ} (hS : S.Finite)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Sᶜ) {C : ℝ} (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ z ∉ S, ‖f z‖ ≤ C * max 1 ‖z‖ ^ d) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ EqOn g f Sᶜ ∧
      ∀ z, ‖g z‖ ≤ C * max 1 ‖z‖ ^ d := by
  induction S, hS using Set.Finite.induction_on generalizing f with
  | empty =>
      refine ⟨f, ?_, fun _ _ => rfl, fun z => hb z (notMem_empty z)⟩
      simpa only [compl_empty, differentiableOn_univ] using hf
  | @insert a S ha hS ih =>
      have hsa : Sᶜ ∈ 𝓝 a := hS.isClosed.isOpen_compl.mem_nhds ha
      let U := Sᶜ ∩ ball a 1
      have hUa : U ∈ 𝓝 a := inter_mem hsa (ball_mem_nhds a zero_lt_one)
      have hsmall : U \ {a} ⊆ (insert a S)ᶜ := by
        intro z hz
        simpa only [mem_compl_iff, mem_insert_iff, not_or] using
          And.intro (fun h => hz.2 (mem_singleton_iff.mpr h)) hz.1.1
      have hbounded : BddAbove (norm ∘ f '' (U \ {a})) := by
        refine ⟨C * max 1 (1 + ‖a‖) ^ d, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have hnorm : ‖z‖ ≤ 1 + ‖a‖ := by
          calc
            ‖z‖ ≤ ‖z - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
            _ ≤ 1 + ‖a‖ := by linarith [(mem_ball_iff_norm.mp hz.1.2).le]
        exact (hb z (hsmall hz)).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le_max_left 1 hnorm) _) hC)
      let f' := update f a (limUnder (𝓝[≠] a) f)
      have hloc : DifferentiableOn ℂ f' U :=
        Complex.differentiableOn_update_limUnder_of_bddAbove hUa (hf.mono hsmall) hbounded
      have hsame : EqOn f' f (insert a S)ᶜ := by
        intro z hz
        simp only [f', update_of_ne (show z ≠ a from fun h => hz (mem_insert_iff.mpr (Or.inl h)))]
      have hfa : DifferentiableAt ℂ f' a := hloc.differentiableAt hUa
      have hf' : DifferentiableOn ℂ f' Sᶜ := by
        intro z hz
        rcases eq_or_ne z a with rfl | hza
        · exact hfa.differentiableWithinAt
        · have hz' : z ∉ insert a S := fun h => (mem_insert_iff.mp h).elim hza hz
          exact ((hf.congr hsame).differentiableAt
            ((hS.insert a).isClosed.isOpen_compl.mem_nhds hz')).differentiableWithinAt
      have hb' (z : ℂ) (hz : z ∉ S) : ‖f' z‖ ≤ C * max 1 ‖z‖ ^ d := by
        rcases eq_or_ne z a with hza | hza
        · rw [hza]
          have hcont : Continuous fun z : ℂ => C * max 1 ‖z‖ ^ d :=
            continuous_const.mul ((continuous_const.max continuous_norm).pow d)
          apply le_of_tendsto_of_tendsto (b := 𝓝[≠] a)
            (tendsto_nhdsWithin_of_tendsto_nhds hfa.continuousAt.norm.tendsto)
            (tendsto_nhdsWithin_of_tendsto_nhds (hcont.continuousAt (x := a)).tendsto)
          filter_upwards [mem_nhdsWithin_of_mem_nhds hsa, eventually_mem_nhdsWithin] with z hzs hza
          have hz' : z ∉ insert a S := fun h => (mem_insert_iff.mp h).elim hza hzs
          rw [hsame hz']
          exact hb z hz'
        · have hz' : z ∉ insert a S := fun h => (mem_insert_iff.mp h).elim hza hz
          rw [hsame hz']
          exact hb z hz'
      obtain ⟨g, hg, heq, hgb⟩ := ih hf' hb'
      exact ⟨g, hg, fun z hz => (heq fun hs => hz (mem_insert_of_mem _ hs)).trans (hsame hz), hgb⟩

/-- A function holomorphic away from finitely many complex numbers with a
polynomial growth bound there agrees with a polynomial on its domain. -/
theorem exists_polynomial_of_finite_punctures_and_growth {S : Set ℂ} (hS : S.Finite)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Sᶜ) {C : ℝ} (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ z ∉ S, ‖f z‖ ≤ C * max 1 ‖z‖ ^ d) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ EqOn p.eval f Sᶜ := by
  obtain ⟨g, hg, he, hb'⟩ := exists_entire_extension_of_finite_punctures hS hf hC d hb
  obtain ⟨p, hp, hpg⟩ := exists_polynomial_of_entire_growth hg hC
    (fun z hz => by simpa only [max_eq_right hz] using hb' z)
  exact ⟨p, hp, fun z hz => (hpg z).trans (he hz)⟩

end Langlands.Analysis
