import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! # From the distributional identity to the scalar identity on occurrences -/

noncomputable section
namespace Langlands.Endoscopy.ScalarComparison

universe u v w z

/-- Weighted character expansion indexed by occurrences, including the common
component-index factor. -/
def expansion {S : Type u} {Test : Type v} {I : Type w} [Fintype I]
    (d : ℂ) (Θ : S → Test → ℂ) (cl : I → S) (weight : I → ℂ) : Test → ℂ :=
  d • ∑ i : I, weight i • Θ (cl i)

/-- Finite comparison after character expansion in AGIKMS Lemma 1.10.2.
The indices in `J` count constituents separately for each inducing occurrence. -/
def ScalarComparisonStatement : Prop :=
  ∀ {S : Type u} [Fintype S] {Test : Type v} {I : Type w} [Fintype I] {J : Type z} [Fintype J]
    (d : ℂ) (_ : d ≠ 0) (Θ : S → Test → ℂ) (_ : LinearIndependent ℂ Θ)
    (cl : I → S) (constituent : J → S)
    (_ : ∀ s, Nat.card {i // cl i = s} = Nat.card {j // constituent j = s})
    (pairing : I → ℂ) (_ : ∀ i, pairing i = 1 ∨ pairing i = -1)
    (scalar : S → ℂ) (_ : ∀ i, ‖scalar (cl i)‖ = 1),
    (expansion d Θ cl pairing = expansion d Θ constituent (scalar ∘ constituent) ↔
      ∀ i, pairing i = scalar (cl i))

/-- Opposite labels on two copies of the same class can average to zero.
This is the obstruction if the unit-norm hypothesis is dropped. -/
theorem opposite_labels {Test : Type v} (d : ℂ) (Θ : Unit → Test → ℂ) :
    expansion d Θ (fun _ : Bool => ()) (fun b => if b then 1 else -1) =
      expansion d Θ (fun _ : Bool => ()) (fun _ => 0) ∧
    ¬ ∀ b : Bool, (if b then 1 else -1 : ℂ) = 0 := by
  simp [expansion]

end Langlands.Endoscopy.ScalarComparison
