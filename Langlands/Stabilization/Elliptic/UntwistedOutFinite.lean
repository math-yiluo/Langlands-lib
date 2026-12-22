import Langlands.Endoscopy.Data.Basic
import Langlands.Endoscopy.Generic.Semisimple

/-! # Finiteness of the outer automorphisms of an untwisted endoscopic datum -/

namespace Langlands.Stabilization.Elliptic

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

set_option autoImplicit false

/-- Let `L` be a matrix L-group whose dual group `L.dual` is Zariski closed in `GL_n(ℂ)` and has
no nontrivial normal subgroup of unipotent matrices. For every endoscopic datum `D` of the
untwisted datum `L.untwisted` and any cocycle `a`, the group `D.Out` of self-equivalences modulo
those acting on the endoscopic dual group by inner automorphisms is finite, of order at most
`n ^ n` for the matrix degree `n = L.n`. -/
def UntwistedOutFiniteStatement : Prop :=
  ∀ {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {a : W → ComplexGL L.n}
    (D : EndoscopicDatum L.untwisted a), L.Algebraic →
    (∀ N : Subgroup L.dual, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) →
    Finite D.Out ∧ Nat.card D.Out ≤ L.n ^ L.n

end Langlands.Stabilization.Elliptic
