import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Analysis.OperatorTrace

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace

/-- A nonzero idempotent commuting with one factor and compressing the other
factor to scalars gives the trace of any irreducible occurrence of the first
factor. The idempotent need not be self-adjoint. -/
def KPCompressedFactorTraceStatement : Prop :=
  ∀ (H G : Type) [Group H] [Group G]
    (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (σ : H →* (E →L[ℂ] E)) (π : G →* (E →L[ℂ] E)) (τ : H →* (F →L[ℂ] F)),
    (∀ h x y, ⟪σ h x, σ h y⟫_ℂ = ⟪x, y⟫_ℂ) →
    (∀ h x y, ⟪τ h x, τ h y⟫_ℂ = ⟪x, y⟫_ℂ) → IsTopologicallyIrreducible τ →
    (∀ h g, Commute (σ h) (π g)) →
    (∀ N : Submodule ℂ E, IsClosed (N : Set E) → (∀ g, ∀ x ∈ N, π g x ∈ N) →
      (∀ h, ∀ x ∈ N, σ h x ∈ N) → N = ⊥ ∨ N = ⊤) →
    ∀ j : F →L[ℂ] E, j ≠ 0 → (∀ h x, j (τ h x) = σ h (j x)) →
    ∀ Q : E →L[ℂ] E, Q ≠ 0 → Q ∘L Q = Q → (∀ h, Commute Q (σ h)) →
    (∀ g, ∃ c : ℂ, Q ∘L π g ∘L Q = c • Q) →
    ∀ (X : E →L[ℂ] E) (Y : F →L[ℂ] F), (∀ g, Commute X (π g)) → Commute X Q →
      X ∘L j = j ∘L Y → IsTraceClass Y →
      (∀ B : E →L[ℂ] E, Q ∘L B = B → IsTraceClass (X ∘L B)) ∧
      operatorTrace (X ∘L Q) = operatorTrace Y

end Langlands.KazhdanPatterson
