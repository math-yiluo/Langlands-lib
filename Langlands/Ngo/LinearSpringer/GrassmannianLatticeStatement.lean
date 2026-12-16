import Langlands.Ngo.LinearSpringer.Points

/-! # Cosets of `GL_n(K[[t]])` and lattices in `K((t))^n` -/

universe u

namespace Langlands.Ngo.LinearSpringer

/-- Over a field `K`, the lattice `g K[[t]]^n` depends exactly on the coset
`g GL_n(K[[t]])`, and the lattices obtained in this way are precisely the finitely generated
`K[[t]]`-submodules of `K((t))^n` spanning it over `K((t))`. -/
def GrassmannianLatticeStatement : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ),
    (∀ g h : GL (Fin n) (LaurentSeries K),
      latticeOf g = latticeOf h ↔ (g : Grassmannian K n) = h) ∧
    (∀ g : GL (Fin n) (LaurentSeries K),
      Submodule.IsLattice (LaurentSeries K) (latticeOf g)) ∧
    (∀ L : Submodule (PowerSeries K) (Fin n → LaurentSeries K),
      Submodule.IsLattice (LaurentSeries K) L → ∃ g, latticeOf g = L)

end Langlands.Ngo.LinearSpringer
