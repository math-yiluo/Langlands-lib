import Langlands.Endoscopy.Parameter.DeligneExtension
import Mathlib.Topology.Algebra.Group.Matrix

/-! # A compact subgroup detecting algebraic subgroups of the Deligne factor -/

namespace Langlands.Endoscopy.Parameter
open DeligneExtension

/-- There is a compact subgroup of the Deligne factor contained in no proper
subgroup cut out by equations in polynomial matrix coefficients. -/
def DeligneCompactStatement : Prop :=
  ∃ K : Subgroup SL₂, IsCompact (K : Set SL₂) ∧ ∀ H : Subgroup SL₂, K ≤ H →
    (∀ s : SL₂, (∀ f g : SL₂ → ℂ, Regular f → Regular g →
      (∀ t ∈ H, f t = g t) → f s = g s) → s ∈ H) → H = ⊤

end Langlands.Endoscopy.Parameter
