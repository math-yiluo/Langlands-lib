import Langlands.Representation.RankinSelberg.TwoBlockDeformationAnalysis
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Analytic scalar evaluations detected by compact averages -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open Filter

universe uV

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- If a countable family of analytic projections detects the normalized scalar
at each parameter, one of the projections detects it at every parameter. -/
theorem exists_uniform_projection
    (L : ℂ → V →ₗ[ℂ] ℂ) (v b : V) (hb : ∀ z, L z b = 1)
    (P : ℕ → ℂ → V →ₗ[ℂ] V)
    (hLP : ∀ k z w, L z (P k z w) = L z w)
    (hP : ∀ (k : ℕ) (w : V) (ℓ : V →ₗ[ℂ] ℂ) (z : ℂ),
      AnalyticAt ℂ (fun y => ℓ (P k y w)) z)
    (h : ∀ z, ∃ k, P k z v = (L z v) • P k z b) :
    ∃ k, ∀ z, P k z v = (L z v) • P k z b := by
  by_contra! hfail
  choose t ht using hfail
  choose ℓ hℓ using fun k => Module.Projective.exists_dual_eq_one ℂ (sub_ne_zero.mpr (ht k))
  let D (k : ℕ) (z : ℂ) :=
    ℓ k (P k z v) * L (t k) (P k z b) - L (t k) (P k z v) * ℓ k (P k z b)
  have hD (k : ℕ) : D k (t k) ≠ 0 := by
    have he := hℓ k
    simp only [map_sub, map_smul, smul_eq_mul] at he
    rw [show D k (t k) = 1 by simpa only [D, hLP, hb, mul_one] using he]
    exact one_ne_zero
  have hDcount (k : ℕ) : {z | D k z = 0}.Countable := by
    by_contra hn
    apply hD k
    exact RankinSelberg.TwoBlockDeformation.eq_zero_of_not_countable
      (fun z => (((hP k v (ℓ k) z).mul (hP k b (L (t k)) z)).sub
        ((hP k v (L (t k)) z).mul (hP k b (ℓ k) z))).differentiableAt) hn (t k)
  have hcover : (Set.univ : Set ℂ) ⊆ ⋃ k, {z | D k z = 0} := by
    intro z _
    obtain ⟨k, hk⟩ := h z
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    change D k z = 0
    simp only [D, hk, map_smul, smul_eq_mul]
    ring
  have hcount := (Set.countable_iUnion hDcount).mono hcover
  exact Cardinal.not_countable_real (by simpa using hcount.preimage Complex.ofReal_injective)

/-- The value of the normalized functional on a fixed vector is entire if
its values are detected by the analytic compact-average projections. -/
theorem analyticAt_functional_of_countable_projections
    (L : ℂ → V →ₗ[ℂ] ℂ) (v b : V) (hb : ∀ z, L z b = 1)
    (P : ℕ → ℂ → V →ₗ[ℂ] V)
    (hLP : ∀ k z w, L z (P k z w) = L z w)
    (hP : ∀ (k : ℕ) (w : V) (ℓ : V →ₗ[ℂ] ℂ) (z : ℂ),
      AnalyticAt ℂ (fun y => ℓ (P k y w)) z)
    (h : ∀ z, ∃ k, P k z v = (L z v) • P k z b)
    (z : ℂ) : AnalyticAt ℂ (fun y => L y v) z := by
  obtain ⟨k, hk⟩ := exists_uniform_projection L v b hb P hLP hP h
  have hne : L z (P k z b) ≠ 0 := by rw [hLP, hb]; exact one_ne_zero
  have hq := (hP k v (L z) z).div (hP k b (L z) z) hne
  apply hq.congr
  filter_upwards [(hP k b (L z) z).continuousAt.eventually_ne hne] with y hy
  change L z (P k y v) / L z (P k y b) = L y v
  rw [hk y, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hy]

end Langlands.NormalizedIntertwining
