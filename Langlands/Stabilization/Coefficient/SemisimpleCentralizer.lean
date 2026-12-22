import Langlands.Stabilization.StandardModel.SigmaData

/-! # Identity components of centralizers of semisimple elements -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Parameter

set_option autoImplicit false

/-- Let `H` be a Zariski-closed subgroup of `GL_n(ℂ)`, connected in the classical topology,
with no nontrivial normal subgroup consisting of unipotent elements, and let `s ∈ H` be
semisimple. A subgroup `C` whose underlying set is the classical identity component of the
centralizer of `s` in `H` is again Zariski closed and has no nontrivial normal subgroup
consisting of unipotent elements. -/
def SemisimpleCentralizerStatement : Prop :=
  ∀ {n : ℕ} (H : Subgroup (ComplexGL n)), StandardModel.Algebraic H →
    IsConnected (H : Set (ComplexGL n)) →
    (∀ N : Subgroup H, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) →
    ∀ s ∈ H, Module.End.IsSemisimple (Matrix.toLin' s.val) →
    ∀ C : Subgroup (ComplexGL n),
      (C : Set (ComplexGL n)) = connectedComponentIn {g | g ∈ H ∧ s * g = g * s} 1 →
      StandardModel.Algebraic C ∧
        ∀ N : Subgroup C, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥

end Langlands.Stabilization.Coefficient
