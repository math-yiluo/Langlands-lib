import Langlands.Ngo.LinearSpringer.BLattice

/-! # Points of the linear affine Springer fibre as lattices over the spectral order -/

universe u

namespace Langlands.Ngo.LinearSpringer

/-- Ngô §3.6.1 for `GL_n`: let `γ` be a matrix over `K[[t]]` with regular reduction and
characteristic polynomial `P`. Then `K((t))^n` is isomorphic to `E = K((t))[x]/(P)` by an
isomorphism carrying `γ` to multiplication by `x`, and for every such isomorphism the cosets in
the Springer fibre of `γ` correspond to the `B`-lattices of `E`, the regular ones to the lattices
`B e` with `e` invertible. -/
def SpringerLatticeStatement : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (γ : Matrix (Fin n) (Fin n) (PowerSeries K)),
    IsRegularMatrix (reduction γ) →
    (∃ φ : (Fin n → LaurentSeries K) ≃ₗ[LaurentSeries K] E γ.charpoly,
      Intertwines γ.charpoly γ φ) ∧
    ∀ φ : (Fin n → LaurentSeries K) ≃ₗ[LaurentSeries K] E γ.charpoly,
      Intertwines γ.charpoly γ φ →
      (∀ g : GL (Fin n) (LaurentSeries K),
        (g : Grassmannian K n) ∈ springerPoints γ ↔
          IsBLattice γ.charpoly (transportLattice γ.charpoly φ g)) ∧
      (∀ L : Submodule (PowerSeries K) (E γ.charpoly), IsBLattice γ.charpoly L →
        ∃ g : GL (Fin n) (LaurentSeries K), transportLattice γ.charpoly φ g = L) ∧
      (∀ g : GL (Fin n) (LaurentSeries K),
        (g : Grassmannian K n) ∈ regularSpringerPoints γ ↔
          ∃ e : (E γ.charpoly)ˣ,
            transportLattice γ.charpoly φ g = orderMultiple γ.charpoly (e : E γ.charpoly))

end Langlands.Ngo.LinearSpringer
