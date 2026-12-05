import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Simple roots of polynomials with polynomial coefficients depend analytically
on the coefficients -/

open Filter Topology

namespace Langlands.Analysis.SeveralComplex

variable {ι : Type*} [Fintype ι]

/-- A polynomial in `t` whose coefficients are polynomials in `c ∈ ℂ^ι`, evaluated at
`(c, t)`, is an analytic function of `(c, t)`. -/
theorem analyticAt_eval_map_eval (μ : Polynomial (MvPolynomial ι ℂ)) (p : (ι → ℂ) × ℂ) :
    AnalyticAt ℂ (fun p : (ι → ℂ) × ℂ => (μ.map (MvPolynomial.eval p.1)).eval p.2) p := by
  have h : (fun p : (ι → ℂ) × ℂ => (μ.map (MvPolynomial.eval p.1)).eval p.2) =
      fun p => ∑ i ∈ Finset.range (μ.natDegree + 1),
        MvPolynomial.eval p.1 (μ.coeff i) * p.2 ^ i := by
    funext p
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact (((AnalyticOnNhd.eval_mvPolynomial (μ.coeff i)) p.1 trivial).comp analyticAt_fst).mul
    (analyticAt_snd.pow i)

/-- Implicit function theorem for a simple root: if `t₀` is a simple root of the polynomial
`μ(c₀, ·)`, whose coefficients are polynomials in `c`, then near `(c₀, t₀)` the zero set of
`μ` is the graph of a function `φ` that is analytic at `c₀` and satisfies `φ c₀ = t₀`. -/
theorem exists_analyticAt_eq_of_eval_eq_zero {μ : Polynomial (MvPolynomial ι ℂ)}
    {c₀ : ι → ℂ} {t₀ : ℂ} (h0 : (μ.map (MvPolynomial.eval c₀)).eval t₀ = 0)
    (h1 : (μ.map (MvPolynomial.eval c₀)).derivative.eval t₀ ≠ 0) :
    ∃ φ : (ι → ℂ) → ℂ, AnalyticAt ℂ φ c₀ ∧ φ c₀ = t₀ ∧
      ∀ᶠ p in 𝓝 (c₀, t₀), (μ.map (MvPolynomial.eval p.1)).eval p.2 = 0 → p.2 = φ p.1 := by
  classical
  set R : (ι → ℂ) × ℂ → ℂ := fun p => (μ.map (MvPolynomial.eval p.1)).eval p.2 with hR
  have hRa : ∀ p, AnalyticAt ℂ R p := analyticAt_eval_map_eval μ
  set F : (ι → ℂ) × ℂ → (ι → ℂ) × ℂ := fun p => (p.1, R p) with hF
  have hFa : AnalyticAt ℂ F (c₀, t₀) := analyticAt_fst.prod (hRa _)
  set D := fderiv ℂ R (c₀, t₀) with hD
  set L : ((ι → ℂ) × ℂ) →L[ℂ] (ι → ℂ) × ℂ :=
    (ContinuousLinearMap.fst ℂ (ι → ℂ) ℂ).prod D with hL
  have hFL : HasFDerivAt F L (c₀, t₀) :=
    hasFDerivAt_fst.prodMk (hRa _).differentiableAt.hasFDerivAt
  -- the derivative of `R` in the `t`-direction is the derivative of `μ(c₀, ·)`
  have hline : HasDerivAt (fun t => R (c₀, t))
      ((μ.map (MvPolynomial.eval c₀)).derivative.eval t₀) t₀ :=
    Polynomial.hasDerivAt (μ.map (MvPolynomial.eval c₀)) t₀
  have hline' : HasDerivAt (fun t => R (c₀, t)) (D (0, 1)) t₀ := by
    have hpath : HasDerivAt (fun t : ℂ => (c₀, t)) ((0 : ι → ℂ), (1 : ℂ)) t₀ :=
      (hasDerivAt_const t₀ c₀).prodMk (hasDerivAt_id t₀)
    exact HasFDerivAt.comp_hasDerivAt (x := t₀) (f := fun t : ℂ => (c₀, t))
      (hRa (c₀, t₀)).differentiableAt.hasFDerivAt hpath
  have hD1 : D (0, 1) ≠ 0 := by
    rw [← hline.unique hline']
    exact h1
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun v hv => ?_
    have hv' : L v = 0 := hv
    simp only [hL, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      Prod.mk_eq_zero] at hv'
    obtain ⟨hv1, hv2⟩ := hv'
    have hvdecomp : v = v.2 • ((0 : ι → ℂ), (1 : ℂ)) := by
      ext
      · simp [hv1]
      · simp
    rw [hvdecomp, map_smul, smul_eq_mul] at hv2
    have hv22 : v.2 = 0 := by
      rcases mul_eq_zero.mp hv2 with h | h
      · exact h
      · exact absurd h hD1
    rw [hvdecomp, hv22, zero_smul]
  let i : ((ι → ℂ) × ℂ) ≃L[ℂ] (ι → ℂ) × ℂ :=
    (LinearEquiv.ofInjectiveEndo (L : ((ι → ℂ) × ℂ) →ₗ[ℂ] (ι → ℂ) × ℂ)
      hinj).toContinuousLinearEquiv
  have hiL : (i : ((ι → ℂ) × ℂ) →L[ℂ] (ι → ℂ) × ℂ) = L := by
    ext v <;> rfl
  have hstrict : HasStrictFDerivAt F (i : ((ι → ℂ) × ℂ) →L[ℂ] (ι → ℂ) × ℂ) (c₀, t₀) := by
    rw [hiL, ← hFL.fderiv]
    exact hFa.hasStrictFDerivAt
  set Φ := hstrict.toOpenPartialHomeomorph F with hΦ
  have hsrc : (c₀, t₀) ∈ Φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hΦF : (Φ : _ → _) = F := hstrict.toOpenPartialHomeomorph_coe
  have hFc₀ : F (c₀, t₀) = (c₀, 0) := by
    simp only [hF, hR]
    rw [h0]
  have hsymm : AnalyticAt ℂ Φ.symm (c₀, 0) := by
    have h := Φ.analyticAt_symm' (i := i) hsrc (by rw [hΦF]; exact hFa)
      (by rw [hΦF, hFL.fderiv, hiL])
    rwa [hΦF, hFc₀] at h
  refine ⟨fun c => (Φ.symm (c, 0)).2, ?_, ?_, ?_⟩
  · have hpath : AnalyticAt ℂ (fun c : ι → ℂ => (c, (0 : ℂ))) c₀ :=
      analyticAt_id.prod analyticAt_const
    exact analyticAt_snd.comp (AnalyticAt.comp_of_eq (y := (c₀, 0)) hsymm hpath rfl)
  · have h := Φ.left_inv hsrc
    rw [hΦF, hFc₀] at h
    simp only [h]
  · filter_upwards [Φ.open_source.mem_nhds hsrc] with p hp hRp
    have hΦp : Φ p = (p.1, 0) := by
      rw [hΦF]
      simp only [hF]
      rw [show R p = 0 from hRp]
    have h := Φ.left_inv hp
    rw [hΦp] at h
    simp only [h]

end Langlands.Analysis.SeveralComplex
