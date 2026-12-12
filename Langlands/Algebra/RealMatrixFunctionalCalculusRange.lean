import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Lagrange

/-! # Functional calculus in the image of a real matrix representation -/

namespace Langlands.Algebra

/-- Real functional calculus on a self-adjoint matrix in the image of an algebra homomorphism
stays in the image, by polynomial interpolation on the finite spectrum. -/
theorem exists_map_eq_cfc {A n : Type*} [Ring A] [Algebra ℝ A] [Fintype n] [DecidableEq n]
    (ρ : A →ₐ[ℝ] Matrix n n ℝ) (a : A) (ha : IsSelfAdjoint (ρ a)) (f : ℝ → ℝ) :
    ∃ b, ρ b = cfc f (ρ a) := by
  classical
  let s := (Matrix.finite_real_spectrum (A := ρ a)).toFinset
  let q := Lagrange.interpolate s id f
  refine ⟨Polynomial.aeval a q, ?_⟩
  calc
    _ = Polynomial.aeval (ρ a) q := (Polynomial.aeval_algHom_apply ρ a q).symm
    _ = cfc q.eval (ρ a) := (cfc_polynomial q (ρ a) ha).symm
    _ = cfc f (ρ a) := by
      apply cfc_congr
      intro x hx
      exact Lagrange.eval_interpolate_at_node f Function.injective_id.injOn
        ((Set.Finite.mem_toFinset _).mpr hx)

end Langlands.Algebra
