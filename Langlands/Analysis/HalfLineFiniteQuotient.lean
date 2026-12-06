import Langlands.Analysis.HalfLineLinearEquation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Square integrability from a finite quotient of a linear system -/

noncomputable section

open MeasureTheory Set

set_option autoImplicit false

namespace Langlands.Analysis

local notation "ray" => volume.restrict (Ioi (1 : ℝ))

/-- The pointwise vector space of square-integrable functions on the positive ray
starting at one. -/
def halfLineL2Submodule : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | MemLp f 2 ray}
  zero_mem' := MemLp.zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

@[simp] theorem mem_halfLineL2Submodule {f : ℝ → ℂ} :
    f ∈ halfLineL2Submodule ↔ MemLp f 2 ray := Iff.rfl

variable {V Q : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Q] [Module ℂ Q]

/-- In a linear family of differential equations, square integrability on the ray `(1, ∞)`
propagates from the kernel of a finite-dimensional quotient along generalized eigenvectors
of its induced endomorphism. -/
theorem memLp_two_of_finiteDimensional_quotient [FiniteDimensional ℂ Q]
    (w : V →ₗ[ℂ] ℝ → ℂ) (A : Module.End ℂ V) (q : V →ₗ[ℂ] Q) (T : Module.End ℂ Q)
    (a : ℝ) (hq : Function.Surjective q) (hAT : ∀ x, q (A x) = T (q x))
    (hker : ∀ x, q x = 0 → MemLp (w x) 2 ray)
    (hd : ∀ x t, HasDerivAt (w x) ((a : ℂ) * w x t - w (A x) t) t)
    (hgap : ∀ lam, T.HasEigenvalue lam → lam.re ≠ a)
    (hsmall : ∀ x (η : ℝ), 0 < η → ∀ B : ℝ, 1 ≤ B → ∃ t ≥ B, ‖w x t‖ ≤ Real.exp (η * t))
    (x : V) : MemLp (w x) 2 ray := by
  let S := halfLineL2Submodule.comap w
  have hgen (lam : ℂ) (n : ℕ) (u : V) (hu : ((T - lam • 1) ^ n) (q u) = 0) : u ∈ S := by
    induction n generalizing u with
    | zero =>
      apply hker u
      simpa only [pow_zero, Module.End.one_apply] using hu
    | succ n ih =>
      by_cases hu0 : q u = 0
      · exact hker u hu0
      have hvec : T.HasGenEigenvector lam (n + 1) (q u) :=
        ⟨Module.End.mem_genEigenspace_nat.mpr hu, hu0⟩
      have hlam := Module.End.hasEigenvalue_of_hasGenEigenvalue
        hvec.hasUnifEigenvalue
      let v := (A - lam • 1) u
      have hqv : q v = (T - lam • 1) (q u) := by
        simp only [v, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          map_sub, map_smul, hAT]
      have hv : v ∈ S := by
        apply ih
        rw [hqv, ← Module.End.mul_apply, ← pow_succ]
        exact hu
      have hcv : Continuous (w v) := continuous_iff_continuousAt.mpr fun t =>
        (hd v t).continuousAt
      have hD (t : ℝ) : HasDerivAt (w u)
          (((a : ℂ) - lam) * w u t + (-w v) t) t := by
        convert hd u t using 1
        simp only [v, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          map_sub, map_smul, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      exact memLp_two_of_hasDerivAt_mul_add hcv.neg
        (show MemLp (w v) 2 ray from hv).neg hD
        (by simpa only [Complex.sub_re, Complex.ofReal_re, sub_ne_zero] using
          (hgap lam hlam).symm) (hsmall u)
  have hle : (⨆ lam : ℂ, T.maxGenEigenspace lam) ≤ S.map q := by
    refine iSup_le fun lam y hy => ?_
    obtain ⟨u, rfl⟩ := hq y
    obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace T lam (q u)).mp hy
    exact ⟨u, hgen lam n u hn, rfl⟩
  rw [Module.End.iSup_maxGenEigenspace_eq_top] at hle
  obtain ⟨u, hu, he⟩ := hle (Submodule.mem_top : q x ∈ (⊤ : Submodule ℂ Q))
  have hdifference : x - u ∈ S := hker (x - u) (by rw [map_sub, he, sub_self])
  have hx : x ∈ S := by simpa only [sub_add_cancel] using S.add_mem hdifference hu
  exact hx

end Langlands.Analysis
