import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! # Generation by the bottom of a Whittaker filtration -/

namespace Langlands.RealReductive

universe u

/-- Triangular commutator conditions that ensure generation by the degree-zero
vectors. For root operators the intended order is by increasing weight. -/
def FilteredWhittakerGeneration : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℂ V] {n : ℕ} (w : Fin n → ℤ)
    (N T : Fin n → Module.End ℂ V) (F : ℤ → Submodule ℂ V) (S : Submodule ℂ V),
    (∀ i, 0 < w i) →
    (∀ m, m < 0 → F m = ⊥) →
    (∀ m, 0 < m → ∀ v ∈ F m, (∀ i, N i v ∈ F (m - w i - 1)) → v ∈ F (m - 1)) →
    (∀ i m, ∀ v ∈ F m, N i v ∈ F (m - w i)) →
    (∀ i m, ∀ v ∈ F m, T i v ∈ F (m + w i)) →
    (∀ i j, i < j → N j * N i - N i * N j ∈
      Submodule.span ℂ (N '' {k | j < k ∧ w k = w i + w j})) →
    (∀ i j, i ≤ j → ∀ m, ∀ v ∈ F m,
      N j (T i v) - T i (N j v) - (if i = j then v else 0) ∈ F (m + w i - w j - 1)) →
    F 0 ≤ S → (∀ i, ∀ v ∈ S, T i v ∈ S) → ∀ m, F m ≤ S

end Langlands.RealReductive
