import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic

/-! # Avoiding the roots of a polynomial along a real ray of exponential roots -/

noncomputable section

open Polynomial

set_option autoImplicit false

namespace Langlands.Global

/-- Let `f ≠ 0` be a complex polynomial and, for `j` in a finite type, let `aⱼ ≠ 0` and `Lⱼ` a
complex linear form. If `Lⱼ λ₀ = cⱼ` with `cⱼ` real and nonzero for every `j`, then for some real
`s` no `aⱼ exp(Lⱼ(s λ₀))` is a root of `f`: for each `j` and each root `z` of `f` at most one real
`s` satisfies `|aⱼ| e^{s cⱼ} = |z|`. -/
theorem exists_real_smul_eval_exp_ne_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    {ι : Type*} [Finite ι] (f : ℂ[X]) (hf : f ≠ 0) (a : ι → ℂ) (ha : ∀ j, a j ≠ 0)
    (L : ι → E →ₗ[ℂ] ℂ) (lam₀ : E) (c : ι → ℝ) (hc : ∀ j, L j lam₀ = c j)
    (hc0 : ∀ j, c j ≠ 0) :
    ∃ s : ℝ, ∀ j, f.eval (a j * Complex.exp (L j ((s : ℂ) • lam₀))) ≠ 0 := by
  classical
  let Z := f.roots.toFinset
  let bad : Set ℝ := ⋃ j, ⋃ z ∈ Z, {s : ℝ | ‖a j‖ * Real.exp (s * c j) = ‖(z : ℂ)‖}
  have hsub : ∀ (j : ι) (z : ℂ), Set.Subsingleton {s : ℝ | ‖a j‖ * Real.exp (s * c j) = ‖z‖} := by
    intro j z s hs s' hs'
    have hpos : 0 < ‖a j‖ := norm_pos_iff.mpr (ha j)
    have h : Real.exp (s * c j) = Real.exp (s' * c j) := by
      have := hs.trans hs'.symm
      exact mul_left_cancel₀ hpos.ne' this
    have h' : s * c j = s' * c j := Real.exp_injective h
    exact mul_right_cancel₀ (hc0 j) h'
  have hfin : bad.Finite := by
    refine Set.finite_iUnion fun j => ?_
    refine Set.Finite.biUnion Z.finite_toSet fun z _ => (hsub j z).finite
  obtain ⟨s, hs⟩ := hfin.infinite_compl.nonempty
  refine ⟨s, fun j hj => hs ?_⟩
  have hroot : a j * Complex.exp (L j ((s : ℂ) • lam₀)) ∈ Z := by
    simp only [Z, Multiset.mem_toFinset]
    exact (mem_roots hf).mpr hj
  refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨_, hroot, ?_⟩⟩
  show ‖a j‖ * Real.exp (s * c j) = ‖a j * Complex.exp (L j ((s : ℂ) • lam₀))‖
  rw [norm_mul, map_smul, hc, smul_eq_mul, Complex.norm_exp]
  congr 2
  simp

end Langlands.Global
