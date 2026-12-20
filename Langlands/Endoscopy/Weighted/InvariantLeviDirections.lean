import Langlands.Endoscopy.Weighted.LocalModel
import Langlands.Endoscopy.Nonstandard.CorootOrbit

/-! # Invariant integral directions for a standard Levi -/

namespace Langlands.Endoscopy.Weighted
open Nonstandard

/-- A finite based action has an invariant regular direction. If the Levi
coroots are spanned by its ambient simple coroots, there is also an invariant
integral direction cutting out precisely the Levi. -/
def InvariantLeviDirectionsStatement {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    (σ : Γ →* D.datum.Aut) (S : Set D.I) : Prop :=
  (∀ g, (σ g).indexEquiv '' D.simple = D.simple) →
  (∃ y : D.X →ₗ[ℤ] ℤ, (∀ g x, y ((σ g).weightEquiv x) = y x) ∧
    ∀ i, y (D.datum.root i) ≠ 0) ∧
  (IsLevi D σ S → SimpleCorootsSpan D S → LeviDirections σ S)

end Langlands.Endoscopy.Weighted
