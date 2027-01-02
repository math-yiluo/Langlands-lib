import Langlands.Stabilization.Local.Archimedean.FiniteTestSpace
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Differentiating a translated finite-order test -/
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace Langlands.Stabilization.Local.Archimedean

/-- Differentiation in the parameter of a translated test, in the norm of
all input derivatives through order `a`, as used in IX.8.7 (10) and (11). -/
def FiniteTestTranslationsStatement : Prop :=
  ∀ {d : ℕ} {s U : Set (EuclideanSpace ℝ (Fin d))} {a : ℕ} (V : FiniteTestSpace s a),
    let _ := V.norm
    let _ := V.space
    ∀ (m : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℂ) (R : ℝ),
    IsOpen U → ContDiff ℝ (a+m : ℕ) g → HasCompactSupport g → 0 ≤ R →
    (∀ j ≤ a+m, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ R) →
    (∀ x ∈ U, tsupport (fun y => g (y-x)) ⊆ s) →
    ∃ f : EuclideanSpace ℝ (Fin d) → V.B, ContDiffOn ℝ m f U ∧
      (∀ x ∈ U, ∀ y, V.eval (f x) y = g (y-x)) ∧
      ∀ x ∈ U, ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ R ∧
        ∀ u y, V.eval (iteratedFDeriv ℝ j f x u) y =
          iteratedFDeriv ℝ j (fun z => g (y-z)) x u

end Langlands.Stabilization.Local.Archimedean
