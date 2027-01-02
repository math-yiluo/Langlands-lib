import Langlands.Stabilization.Local.Archimedean.LaplacianIntegration
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Normed model for the auxiliary test space at finite order -/
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace Langlands.Stabilization.Local.Archimedean

/-- Functions of order `a` with support in `s`, with the maximum of the
uniform derivative norms. The support is always required to be compact. -/
structure FiniteTestSpace {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) (a : ℕ) where
  B : Type
  [norm : NormedAddCommGroup B]
  [space : NormedSpace ℝ B]
  eval : B →ₗ[ℝ] EuclideanSpace ℝ (Fin n) → ℂ
  inj : Function.Injective eval
  test : ∀ b, FiniteOrderTest s a (eval b)
  onto : ∀ φ, FiniteOrderTest s a φ → ∃ b, eval b = φ
  bound : ∀ b R, 0 ≤ R → (‖b‖ ≤ R ↔ ∀ j ≤ a, ∀ x, ‖iteratedFDeriv ℝ j (eval b) x‖ ≤ R)

/-- The normed realization exists on any prescribed support region. -/
def FiniteTestSpaceStatement : Prop :=
  ∀ {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) (a : ℕ), Nonempty (FiniteTestSpace s a)

end Langlands.Stabilization.Local.Archimedean
