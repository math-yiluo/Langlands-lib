import Langlands.GroupScheme.Loop.Lattice
import Langlands.Ngo.LinearSpringer.Points

/-! # Field points of the lattice functor -/

universe u

namespace Langlands.Ngo.LinearSpringer

open Langlands.GroupScheme

/-- Over a field the two lattice predicates agree. The resulting equivalence from matrix
cosets to the lattices of the disc functor takes the class of `g` to `g K[[t]]^n`. -/
def FieldLatticeStatement : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ),
    (∀ L : Loop.DiscSubmodule n K,
      Loop.IsLattice L ↔ Submodule.IsLattice (LaurentSeries K) L) ∧
    ∃ e : Grassmannian K n ≃ Loop.Lattice n K,
      ∀ g : GL (Fin n) (LaurentSeries K), (e g).val = latticeOf g

end Langlands.Ngo.LinearSpringer
