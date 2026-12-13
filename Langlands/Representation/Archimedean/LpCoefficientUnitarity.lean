import Langlands.Analysis.LpRightTranslate
import Langlands.Representation.Archimedean.HarishChandraPair
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Unitarity from a model by Lᵖ coefficients -/

noncomputable section

open MeasureTheory Filter Langlands.Analysis
open scoped InnerProductSpace Topology
set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

section Skew

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem re_inner_vanish (x y : E) (M : ℝ)
    (h : ∀ t : ℝ, ‖x + (t : ℂ) • y‖ ≤ ‖x‖ + t ^ 2 * M) :
    (⟪x,y⟫_ℂ).re = 0 := by
  let r := (⟪x,y⟫_ℂ).re
  have hmin : IsLocalMin (fun t : ℝ => t * t * (M * ‖x‖) - t * r) 0 := by
    apply Eventually.of_forall
    intro t
    have H := (re_inner_le_norm (𝕜 := ℂ) x (x + (t : ℂ) • y)).trans
      (mul_le_mul_of_nonneg_left (h t) (norm_nonneg x))
    rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at H
    simp [sq] at H
    dsimp [r]
    linarith
  have hi := hasDerivAt_id' (0 : ℝ)
  have he := hmin.hasDerivAt_eq_zero (((hi.mul hi).mul_const (M * ‖x‖)).sub (hi.mul_const r))
  simpa [r] using he

private theorem skew_of_bound (D : Module.End ℂ E)
    (h : ∀ x : E, ∃ M : ℝ, ∀ t : ℝ, ‖x + (t : ℂ) • D x‖ ≤ ‖x‖ + t ^ 2 * M)
    (x y : E) : ⟪D x,y⟫_ℂ + ⟪x,D y⟫_ℂ = 0 := by
  have hz (v : E) : (⟪v,D v⟫_ℂ).re = 0 := by
    obtain ⟨M,hM⟩ := h v
    exact re_inner_vanish v (D v) M hM
  have hr (v : E) : (⟪D x,v⟫_ℂ + ⟪x,D v⟫_ℂ).re = 0 := by
    have H := hz (x+v)
    simp only [map_add, inner_add_left, inner_add_right, Complex.add_re, hz] at H
    have hs : (⟪D x,v⟫_ℂ).re = (⟪v,D x⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) (D x) v
    rw [Complex.add_re, hs]
    linarith
  apply Complex.ext
  · exact hr y
  · have H := hr (Complex.I • y)
    rw [map_smul, inner_smul_right, inner_smul_right, ← mul_add] at H
    simp at H ⊢
    linarith

end Skew

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V G : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [Group G] [MeasurableSpace G]
    (P : HarishChandraPair K L) (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The coefficient map realizes the compact action and real infinitesimal
actions by right translates and their derivatives on the same group. -/
structure RightCoefficientModel (T : V →ₗ[ℂ] (G → ℂ)) : Prop where
  measurable : ∀ x, Measurable (T x)
  translate : ∀ k : K, ∃ b : G, ∀ x g, T (ρ k x) g = T x (g * b)
  derivative : ∀ X ∈ P.realForm, ∃ a : ℝ → G, Measurable a ∧ a 0 = 1 ∧
    ∀ x, HasRightDerivative a (T x) (T (π X x))

variable {P ρ π} [MeasurableMul₂ G] {T : V →ₗ[ℂ] (G → ℂ)} {μ : Measure G}
  [SFinite μ] [μ.IsMulRightInvariant]

/-- No invariant norm on the original carrier is assumed. The Lᵖ norms may diverge
as p tends to two, provided all ratios with nonzero denominator vector stay bounded. -/
theorem RightCoefficientModel.isUnitarizable (h : P.RightCoefficientModel ρ π T)
    (v : V) (hv : v ≠ 0)
    (hmem : ∀ x p, 2 < p → MemLp (T x) (.ofReal p) μ)
    (hpos : ∀ p, 2 < p → 0 < lpNorm (T v) (.ofReal p) μ)
    (hdom : ∀ x, x ≠ 0 → ∀ y, ∃ C : ℝ, ∀ p, 2 < p →
      lpNorm (T y) (.ofReal p) μ ≤ C * lpNorm (T x) (.ofReal p) μ) :
    P.IsUnitarizable ρ π := by
  obtain ⟨N⟩ := nonempty_lpLimitNorm T v hv hmem hpos hdom
  let : Norm V := N.norm
  let : NormedAddCommGroup V := NormedAddCommGroup.ofCore N.core
  let : NormedSpace ℂ V := NormedSpace.ofCore N.core
  let : InnerProductSpace ℂ V := InnerProductSpace.ofNorm ℂ N.parallelogram
  have hinv (k : K) (x y : V) : ⟪ρ k x,ρ k y⟫_ℂ = ⟪x,y⟫_ℂ := by
    obtain ⟨b,hb⟩ := h.translate k
    have hi (z : V) : ‖ρ k z‖ = ‖z‖ := N.eq_of_rightTranslate z _ b (hb z) (hmem z)
    rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four x y]
    simp only [← map_smul, ← map_add, ← map_sub, hi]
  refine ⟨{ toInnerProductCore := InnerProductSpace.toCore, invariant := hinv }, ?_⟩
  intro X hX x y
  obtain ⟨a,ha,ha0,hd⟩ := h.derivative X hX
  refine skew_of_bound (π X) (fun u => ?_) x y
  let z := π X (π X u)
  exact ⟨‖z‖, N.add_smul_le_of_rightDeriv hmem u (π X u) z a ha ha0 (hd u) (hd (π X u))
    (fun g => continuous_iff_continuousAt.mpr fun t => (hd z g t).continuousAt) (h.measurable z)⟩

end Langlands.Archimedean.HarishChandraPair
