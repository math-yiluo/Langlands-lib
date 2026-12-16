import Langlands.Ngo.LinearSpringer.BLattice

/-! # The local Picard group of the linear affine Springer fibre -/

universe u

namespace Langlands.Ngo.LinearSpringer

/-- Ngô §3.6.1 for `GL_n`, the local Picard group: with `γ` and `φ` as in
`SpringerLatticeStatement`, conjugation by `φ` identifies the units of `E` with the centralizer
of `γ` in `GL_n(K((t)))`, the units of `B` with the centralizer elements with entries in
`K[[t]]`, and the action of the centralizer on cosets with multiplication of lattices. In
particular `localPicard γ` is isomorphic to `Eˣ/Bˣ`. -/
def SpringerPicardStatement : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (γ : Matrix (Fin n) (Fin n) (PowerSeries K)),
    IsRegularMatrix (reduction γ) →
    ∀ φ : (Fin n → LaurentSeries K) ≃ₗ[LaurentSeries K] E γ.charpoly,
      Intertwines γ.charpoly γ φ →
      ∃ Ψ : (E γ.charpoly)ˣ ≃*
          centralizerGL (γ.map (algebraMap (PowerSeries K) (LaurentSeries K))),
        (∀ (e : (E γ.charpoly)ˣ) (v : Fin n → LaurentSeries K),
          φ (Matrix.mulVec
              (((Ψ e : GL (Fin n) (LaurentSeries K))) : Matrix (Fin n) (Fin n) (LaurentSeries K))
              v) = (e : E γ.charpoly) * φ v) ∧
        (∀ e : (E γ.charpoly)ˣ,
          (Ψ e : GL (Fin n) (LaurentSeries K)) ∈ integralGL K n ↔ e ∈ orderUnits γ.charpoly) ∧
        (∀ (e : (E γ.charpoly)ˣ) (g : GL (Fin n) (LaurentSeries K)),
          transportLattice γ.charpoly φ ((Ψ e : GL (Fin n) (LaurentSeries K)) * g) =
            mulSubmodule γ.charpoly (e : E γ.charpoly) (transportLattice γ.charpoly φ g)) ∧
        ∃ Θ : localPicard γ ≃ (E γ.charpoly)ˣ ⧸ orderUnits γ.charpoly,
          ∀ e : (E γ.charpoly)ˣ,
            Θ (QuotientGroup.mk (Ψ e) : localPicard γ) = QuotientGroup.mk e

end Langlands.Ngo.LinearSpringer
