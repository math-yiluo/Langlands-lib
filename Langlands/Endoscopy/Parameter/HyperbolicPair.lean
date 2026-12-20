import Langlands.Endoscopy.Parameter.LocalGL
import Langlands.Endoscopy.Parameter.ConjugateDuality

/-! # Adding two copies of a conjugate self-dual block -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Matrix LocalKind

universe u

/-- An Arthur parameter can be enlarged by a pair of equal conjugate
self-dual blocks without changing its prescribed sign. The determinant
is unchanged for ordinary self-duality. -/
def HyperbolicPairStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {k : LocalKind}
    {m n N : ℕ} (_h : N = m + (n + n)) (D : ConjugationData (ASource k W))
    (ρ : ARep k W m) (σ : ARep k W n) (ε : ℂ), (ε = 1 ∨ ε = -1) →
    (m ≠ 0 → HasParity D ρ.val ε) → IsConjugateSelfDual D σ.val →
    ∃ τ : ARep k W N, HasParity D τ.val ε ∧
      (∀ g, trace (τ.val g).val = trace (ρ.val g).val + (trace (σ.val g).val + trace (σ.val g).val)) ∧
      (D = .untwisted _ → GeneralLinearGroup.det.comp τ.val = GeneralLinearGroup.det.comp ρ.val)

end Langlands.Endoscopy.Parameter
