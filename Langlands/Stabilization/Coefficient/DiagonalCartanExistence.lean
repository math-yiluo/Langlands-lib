import Langlands.Stabilization.Coefficient.Outer
import Langlands.Stabilization.StandardModel.SigmaData

/-! # Maximal tori of connected reductive matrix groups -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Parameter

set_option autoImplicit false

/-- A Zariski-closed subgroup of `GL_n(ℂ)` that is connected in the classical topology and has
no nontrivial normal subgroup consisting of unipotent elements has the maximal-torus structure
`HasDiagonalCartan`: a diagonalizable torus whose translates under the normalizer are conjugate
under the group, and such that a normalizing element centralizing the torus acts on the group by
an inner automorphism. -/
def DiagonalCartanExistenceStatement : Prop :=
  ∀ {n : ℕ} (H : Subgroup (ComplexGL n)), StandardModel.Algebraic H →
    IsConnected (H : Set (ComplexGL n)) →
    (∀ N : Subgroup H, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) →
    HasDiagonalCartan H

end Langlands.Stabilization.Coefficient
