import Langlands.GroupScheme.Torus.LatticeGaloisContinuityStatement
import Mathlib.FieldTheory.IsSepClosed

/-! # Regular rational coordinates on a torus -/

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

/-- Equivariant additive coordinates avoiding any finite list of nonzero characters. -/
def PairTorusCoordinatesStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    (S : CommGroupScheme (Spec (CommRingCat.of F))),
    let T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S
    IsSplitTorus T.toGrp → ∀ {ι : Type} [Finite ι] (c : ι → characterLattice T),
      (∀ i, c i ≠ 0) → ∃ X : characterLattice T →ₗ[ℤ] K,
        (∀ σ : K ≃ₐ[F] K, ∀ χ, X (characterLattice.galoisRepresentation F K S σ χ) = σ (X χ)) ∧
        ∀ i, X (c i) ≠ 0

end Langlands.Stabilization.Elliptic.GaloisTransfer
