import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Reflection and bounded holomorphic multipliers -/

noncomputable section

open Function Set
open scoped ComplexConjugate ComplexInnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [StarAddMonoid E] [StarModule ℂ E] [ContinuousStar E]

/-- The involution on a multiplier on a reflection-invariant tube,
with reflection in the imaginary axis. -/
def reflectedMultiplier (f : E → ℂ) (z : E) : ℂ :=
  conj (f (-star z))

theorem differentiableOn_reflectedMultiplier {D : Set E} (hD : IsOpen D)
    (hR : ∀ z ∈ D, -star z ∈ D) {f : E → ℂ} (hf : DifferentiableOn ℂ f D) :
    DifferentiableOn ℂ (reflectedMultiplier f) D := by
  intro z hz
  have ho : DifferentiableAt ℂ f (-star z) := (hf _ (hR z hz)).differentiableAt
    (hD.mem_nhds (hR z hz))
  have hn : DifferentiableAt ℂ (f ∘ fun x : E => -x) (star z) :=
    ho.comp (star z) differentiable_id.differentiableAt.neg
  have h2 := hn.star_star
  rw [star_star] at h2
  exact h2.differentiableWithinAt

/-- The principal square root of the difference from a scalar square.
The branch is used on the right half-plane. -/
def reflectedMultiplierSquareRoot (f : E → ℂ) (k : ℝ) (z : E) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * Complex.log (((k ^ 2 : ℝ) : ℂ) - reflectedMultiplier f z * f z))

/-- Boundedness on a symmetric open set places the radicand in the right
half-plane. The principal branch is holomorphic, bounded and fixed by
reflection. It gives the sum of two reflected squares used in the
multiplier norm estimate. -/
theorem reflectedMultiplierSquareRoot_spec {D : Set E} (hD : IsOpen D)
    (hR : ∀ z ∈ D, -star z ∈ D) {f : E → ℂ} (hf : DifferentiableOn ℂ f D)
    {k : ℝ} (hk : 0 < k) (hBound : ∀ z ∈ D, ‖f z‖ < k) :
    let g := reflectedMultiplierSquareRoot f k
    DifferentiableOn ℂ g D ∧ ∀ z ∈ D,
      reflectedMultiplier g z = g z ∧ ‖g z‖ ≤ 2 * k ∧
        reflectedMultiplier f z * f z + reflectedMultiplier g z * g z = (k ^ 2 : ℝ) := by
  intro g
  let w (z : E) := ((k ^ 2 : ℝ) : ℂ) - reflectedMultiplier f z * f z
  have hMul (z : E) (hz : z ∈ D) : ‖reflectedMultiplier f z * f z‖ < k ^ 2 := by
    rw [norm_mul, reflectedMultiplier, Complex.norm_conj, pow_two]
    exact (mul_le_mul_of_nonneg_right (hBound _ (hR z hz)).le (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left (hBound z hz) hk)
  have hW (z : E) (hz : z ∈ D) : w z ∈ Complex.slitPlane := by
    left
    simp only [w, Complex.sub_re, Complex.ofReal_re]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt (hMul z hz))
  have hwStar (z : E) : w (-star z) = conj (w z) := by
    simp [w, reflectedMultiplier, map_mul, mul_comm]
  have hEqG (z : E) : g z = Complex.exp ((1 / 2 : ℂ) * Complex.log (w z)) := rfl
  refine ⟨?_, fun z hz => ?_⟩
  · have hd : DifferentiableOn ℂ w D :=
      (differentiableOn_const _).sub ((differentiableOn_reflectedMultiplier hD hR hf).mul hf)
    intro z hz
    have hlog := (Complex.differentiableAt_log (hW z hz)).comp_differentiableWithinAt z (hd z hz)
    exact Complex.differentiableAt_exp.comp_differentiableWithinAt z (hlog.const_mul _)
  · have hfixed : reflectedMultiplier g z = g z := by
      rw [reflectedMultiplier, hEqG, hwStar, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (hW z hz)),
        ← Complex.exp_conj, hEqG]
      simp [map_ofNat]
    have hsquare : g z * g z = w z := by
      rw [hEqG, ← Complex.exp_add, show (1 / 2 : ℂ) * Complex.log (w z) +
        (1 / 2 : ℂ) * Complex.log (w z) = Complex.log (w z) by ring,
        Complex.exp_log (Complex.slitPlane_ne_zero (hW z hz))]
    refine ⟨hfixed, ?_, ?_⟩
    · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [pow_two ‖g z‖, ← norm_mul, hsquare]
      calc
        ‖w z‖ ≤ k ^ 2 + ‖reflectedMultiplier f z * f z‖ := by
          have h := norm_sub_le ((k ^ 2 : ℝ) : ℂ) (reflectedMultiplier f z * f z)
          rwa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg k)] at h
        _ ≤ (2 * k) ^ 2 := by linarith [sq_nonneg k, (hMul z hz).le]
    · rw [hfixed, hsquare]
      show reflectedMultiplier f z * f z + (((k ^ 2 : ℝ) : ℂ) - reflectedMultiplier f z * f z) = _
      ring

end Reflection

section Extension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (D : Submodule ℂ H)
  {R : Type*} [Ring R] [Algebra ℂ R] [Star R]
  (ρ : R →ₐ[ℂ] Module.End ℂ D)
  (hAdj : ∀ (a : R) (x y : D), inner ℂ (ρ a x) y = inner ℂ x (ρ (star a) y))
include hAdj

/-- A sum of two reflected squares gives an operator norm bound on the
dense packet subspace. This implication uses the positive inner product
and the adjoint law for the multiplier action. -/
theorem norm_multiplier_le_of_sum_star_mul {a b : R} {k : ℝ} (hk : 0 ≤ k)
    (h : star a * a + star b * b = algebraMap ℂ R ((k ^ 2 : ℝ) : ℂ)) (x : D) :
    ‖ρ a x‖ ≤ k * ‖x‖ := by
  have heq : inner ℂ (ρ a x) (ρ a x) + inner ℂ (ρ b x) (ρ b x) =
      inner ℂ x (((k ^ 2 : ℝ) : ℂ) • x) := by
    calc
      _ = inner ℂ x (ρ (star a * a + star b * b) x) := by
        simp only [hAdj, map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, inner_add_right]
      _ = _ := by rw [h, ρ.commutes, Module.algebraMap_end_apply]
  have hr : ‖ρ a x‖ ^ 2 + ‖ρ b x‖ ^ 2 = k ^ 2 * ‖x‖ ^ 2 := by
    have h2 := congrArg (fun z : ℂ => z.re) heq
    simp only [Complex.add_re, inner_smul_right, Complex.re_ofReal_mul] at h2
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ρ a x),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ρ b x),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x]
    simpa using h2
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))).mp
  rw [mul_pow]
  linarith [sq_nonneg ‖ρ b x‖]

/-- A multiplier algebra with an adjoint law and square certificates
acts by bounded operators on the Hilbert completion. The extension
preserves multiplication and adjoints, and each individual certificate
gives its stated norm bound. -/
theorem exists_multiplierExtension [CompleteSpace H]
    (hD : Dense (D : Set H))
    (hcert : ∀ a : R, ∃ (k : ℝ) (b : R), 0 ≤ k ∧
      star a * a + star b * b = algebraMap ℂ R ((k ^ 2 : ℝ) : ℂ)) :
    ∃ T : R →ₐ[ℂ] (H →L[ℂ] H),
      (∀ (a : R) (x : D), T a (x : H) = (ρ a x : H)) ∧
      (∀ a, T (star a) = (T a).adjoint) ∧
      ∀ (a b : R) (k : ℝ), 0 ≤ k →
        star a * a + star b * b = algebraMap ℂ R ((k ^ 2 : ℝ) : ℂ) → ‖T a‖ ≤ k := by
  let inc := D.subtype
  have hd : DenseRange inc := by simpa [inc, Submodule.range_subtype] using hD
  let ρD (a : R) := inc.comp (ρ a)
  let L (a : R) := (ρD a).extendOfNorm inc
  have hBound (a b : R) (k : ℝ) (hk : 0 ≤ k)
      (h : star a * a + star b * b = algebraMap ℂ R ((k ^ 2 : ℝ) : ℂ)) (x : D) :
      ‖ρD a x‖ ≤ k * ‖inc x‖ := norm_multiplier_le_of_sum_star_mul D ρ hAdj hk h x
  have hL (a : R) (x : D) : L a (x : H) = (ρ a x : H) := by
    obtain ⟨k, b, hk, h⟩ := hcert a
    exact LinearMap.extendOfNorm_eq hd ⟨k, hBound a b k hk h⟩ x
  have hExt {A B : H →L[ℂ] H} (h : ∀ x : D, A x = B x) : A = B := by
    exact DFunLike.coe_injective (hd.equalizer A.continuous B.continuous (funext h))
  let T : R →ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := L
      map_one' := hExt fun x => by rw [hL, map_one]; rfl
      map_zero' := hExt fun x => by rw [hL, map_zero]; rfl
      map_mul' := fun a b => hExt fun x => by
        change L (a * b) x = L a (L b x)
        rw [hL (a * b), hL b, hL a, map_mul, Module.End.mul_apply]
      map_add' := fun a b => hExt fun x => by
        change L (a + b) x = L a x + L b x
        rw [hL (a + b), hL a, hL b, map_add, LinearMap.add_apply]
        rfl
      commutes' := fun r => hExt fun x => by
        rw [hL, ρ.commutes, Module.algebraMap_end_apply]
        rfl }
  refine ⟨T, hL, ?_, fun a b k hk h => LinearMap.opNorm_extendOfNorm_le hd hk (hBound a b k hk h)⟩
  intro a
  have hEq (x y : H) : inner ℂ (L a x) y = inner ℂ x (L (star a) y) := by
    have hy (v : D) : ∀ u : H, inner ℂ (L a u) (v : H) = inner ℂ u (L (star a) v) := by
      have h := hd.equalizer
        (show Continuous (fun u : H => inner ℂ (L a u) (v : H)) by fun_prop)
        (show Continuous (fun u : H => inner ℂ u (L (star a) v)) by fun_prop)
        (funext fun u => by
          change inner ℂ (L a u) (v : H) = inner ℂ (u : H) (L (star a) v)
          rw [hL a u, hL (star a) v]
          exact hAdj a u v)
      exact congr_fun h
    have hx := hd.equalizer
      (show Continuous (fun v : H => inner ℂ (L a x) v) by fun_prop)
      (show Continuous (fun v : H => inner ℂ x (L (star a) v)) by fun_prop)
      (funext fun v => hy v x)
    exact congr_fun hx y
  ext y
  apply ext_inner_left ℂ
  intro x
  exact (hEq x y).symm.trans (ContinuousLinearMap.adjoint_inner_right (L a) x y).symm

end Extension

end Langlands.Analysis
