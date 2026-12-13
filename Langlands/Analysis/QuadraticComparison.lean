import Langlands.Analysis.QuadraticStationaryPhaseStatement
import Langlands.Analysis.DilationDifference
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Quadratic oscillatory integrals and approximation on conical domains -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis

open MeasureTheory Filter Module
open scoped ContDiff Topology

universe u

/-- The integral with quadratic phase at frequency `s⁻²`. -/
def quadraticIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (B : LinearMap.BilinForm ℝ E)
    (a : E → ℂ) (s : ℝ) : ℂ :=
  ∫ x, Complex.exp (Complex.I * ((B x x / s^2 : ℝ) : ℂ)) * a x ∂μ

/-- Normalize by the dimension of an ambient space. -/
def quadraticNormalize (d : ℕ) (f : ℝ → ℂ) (s : ℝ) : ℂ := (s : ℂ)⁻¹ ^ d * f s

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {B : LinearMap.BilinForm ℝ E}

theorem quadraticNormalize_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : LinearMap.BilinForm ℝ E) (a : E → ℂ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    quadraticNormalize (n + finrank ℝ E) (quadraticIntegral μ B a) s =
      (s : ℂ)⁻¹ ^ n * ∫ x, Complex.exp (Complex.I * (B x x : ℂ)) * a (s • x) ∂μ := by
  have h := μ.integral_comp_smul_of_nonneg
    (fun x => Complex.exp (Complex.I * ((B x x / s^2 : ℝ) : ℂ)) * a x) s (hR := hs.le)
  have he (x : E) : B (s • x) (s • x) / s^2 = B x x := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero _ hs.ne')]
  simp only [he, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← inv_pow] at h
  rw [quadraticNormalize, pow_add, mul_assoc, quadraticIntegral, h]

/-- A sequence of errors given by oscillatory integrals over a space of
rank `r`. The amplitudes, supported in a common ball, tend to zero in all
uniform derivative seminorms on a fixed open conull set. -/
def IsQuadraticError (r : ℕ) (D : ℕ → ℝ → ℂ) : Prop :=
  ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (_ : MeasurableSpace V) (_ : BorelSpace V) (ν : Measure V) (_ : ν.IsAddHaarMeasure)
    (Q : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) (S : Set V) (R : ℝ) (a : ℕ → V → ℂ),
    finrank ℝ V = r ∧ Q.IsSymm ∧ (∀ x, J (J x) = x) ∧ (∀ x y, Q (J x) y = Q x (J y)) ∧
    (∀ x, x ≠ 0 → 0 < Q (J x) x) ∧ IsOpen S ∧ (∀ᵐ x ∂ν, x ∈ S) ∧
    (∀ x ∈ S, ∀ b c : ℝ, 0 < b → 0 < c → b • (x + J x) + c • (x - J x) ∈ S) ∧
    0 < R ∧ (∀ k x, R ≤ ‖x‖ → a k x = 0) ∧ (∀ k, ContDiffOn ℝ ∞ (a k) S) ∧
    (∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ j ≤ N, ∀ x ∈ S, ‖iteratedFDeriv ℝ j (a k) x‖ ≤ ε) ∧
    ∀ k s, 0 < s → D k s = quadraticIntegral ν Q (a k) s

theorem IsQuadraticError.uniform (hd : QuadraticDilationEstimateStatement.{u})
    {r : ℕ} {D : ℕ → ℝ → ℂ} (h : IsQuadraticError.{u} r D) (n : ℕ) :
    Tendsto (fun p : ℕ × ℝ => dilationDifference n (quadraticNormalize (n + r) (D p.1)) p.2)
      (atTop ×ˢ 𝓟 (Set.Ioc 0 1)) (𝓝 0) := by
  obtain ⟨V,_,_,_,_,_,ν,_,Q,J,S,R,a,rfl,hQ,hJ,hA,hP,hS,hν,hst,hR,hb,hs,hlim,he⟩ := h
  obtain ⟨N,C,hC,hest⟩ := hd V ν Q hQ J hJ hA hP S hS hν hst n R hR
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_prod_principal_iff.mpr ?_
  filter_upwards [hlim N (ε / 2 / C) (div_pos (half_pos hε) hC)] with k hk
  intro t ht
  have ht' := hest (a k) (hb k) (hs k) _ (div_pos (half_pos hε) hC).le hk t ht.1 ht.2
  rw [mul_div_cancel₀ _ hC.ne'] at ht'
  simp only [dist_zero_right]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  convert ht' using 2
  apply dilationDifference.congr n ht.1
  intro s hpos
  unfold quadraticNormalize
  rw [he k s hpos]
  exact quadraticNormalize_integral ν Q (a k) n hpos

/-- Comparison with compact amplitudes on an ambient vector space, up to a
finite sum of errors on lower dimensional conical domains. -/
def HasQuadraticComparison (μ : Measure E) (B : LinearMap.BilinForm ℝ E)
    (r : ℕ) (z : ℂ) (F : ℝ → ℂ) : Prop :=
  ∃ (a : ℕ → E → ℂ) (m : ℕ) (D : Fin m → ℕ → ℝ → ℂ),
    (∀ k, ContDiff ℝ ∞ (a k)) ∧ (∀ k, HasCompactSupport (a k)) ∧
    Tendsto (fun k => a k 0) atTop (𝓝 z) ∧ (∀ i, IsQuadraticError.{u} r (D i)) ∧
    ∀ k s, 0 < s → quadraticIntegral μ B (a k) s - F s = ∑ i, D i k s

private theorem limit_of_uniform_errors {f : ℝ → ℂ} {g : ℕ → ℝ → ℂ} {y : ℕ → ℂ} {z : ℂ}
    (hg : ∀ k, Tendsto (g k) (𝓝[>] 0) (𝓝 (y k))) (hy : Tendsto y atTop (𝓝 z))
    (herr : Tendsto (fun p : ℕ × ℝ => g p.1 p.2 - f p.2)
      (atTop ×ˢ 𝓟 (Set.Ioc 0 1)) (𝓝 0)) : Tendsto f (𝓝[>] 0) (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  obtain ⟨k,hk,hk'⟩ := ((Metric.tendsto_nhds.mp hy _ he).and
    (eventually_prod_principal_iff.mp (Metric.tendsto_nhds.mp herr _ he))).exists
  filter_upwards [Metric.tendsto_nhds.mp (hg k) _ he, Ioc_mem_nhdsGT zero_lt_one] with t ht ht'
  have hk'' : dist (f t) (g k t) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    simpa only [dist_zero_right] using hk' t ht'
  exact (dist_triangle4 (f t) (g k t) (y k) z).trans_lt (by linarith)

/-- After normalization and cancellation the comparison has a limit determined
by the ambient phase and the limiting value of the compact amplitudes at zero. -/
theorem quadraticComparison_limit (hp : QuadraticStationaryPhaseStatement.{u})
    (hd : QuadraticDilationEstimateStatement.{u}) (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : LinearMap.BilinForm ℝ E) (hs : B.IsSymm) (hn : B.Nondegenerate) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (n r : ℕ), n + r = finrank ℝ E → ∀ (z : ℂ) (F : ℝ → ℂ),
      HasQuadraticComparison μ B r z F →
      Tendsto (dilationDifference n (quadraticNormalize (n+r) F)) (𝓝[>] 0) (𝓝 (c*z)) := by
  obtain ⟨c,hc,hph⟩ := hp E μ B hs hn
  refine ⟨c,hc,?_⟩
  rintro n r hdim z F ⟨a,m,D,ha,hb,hz,hD,h⟩
  let g (k : ℕ) := dilationDifference n (quadraticNormalize (n+r) (quadraticIntegral μ B (a k)))
  apply limit_of_uniform_errors (g := g) _ (hz.const_mul c)
  · have H := tendsto_finsetSum (a := fun _ : Fin m => (0 : ℂ)) Finset.univ
      (fun i _ => (hD i).uniform hd n)
    simp only [Finset.sum_const_zero] at H
    apply H.congr'
    refine eventually_prod_principal_iff.mpr (Eventually.of_forall fun k t ht => ?_)
    let L (i : Fin m) := quadraticNormalize (n+r) (D i k)
    change ∑ i, dilationDifference n (L i) t = g k t - dilationDifference n _ t
    rw [← congrFun (dilationDifference.sum n Finset.univ L) t]
    unfold g
    rw [← Pi.sub_apply, ← dilationDifference.sub]
    apply dilationDifference.congr n ht.1
    intro s hs'
    simp only [L, Pi.sub_apply, quadraticNormalize, ← Finset.mul_sum, ← mul_sub, h k s hs']
  · intro k
    apply dilationDifference.tendsto
    rw [hdim, ← Nat.zero_add (finrank ℝ E)]
    apply (hph (a k) (ha k) (hb k)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [pow_zero, one_mul] using
      (quadraticNormalize_integral μ B (a k) 0 (show 0 < t from ht)).symm

end Langlands.Analysis
