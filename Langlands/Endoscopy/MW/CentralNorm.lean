import Langlands.Endoscopy.MW.LeviNorm

/-! # Central translations of a norm chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer TwistedTransferFactor LeviNorm

/-- Central cocharacters map into the endoscopic center. For a descending
chart every rational parameter gives a rational central translation that
preserves matching in both directions. -/
def CentralNormStatement : Prop :=
  (∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {G H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
    (N : NormChart α θ), N.WeylCompatibility →
    ∀ ψ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G, IsCentral ψ →
      ∃ ν : cocharacterLattice N.P.torus, CommGroupScheme.groupHom ν ≫ N.P.inclusion = ψ ∧
        IsCentral (CommGroupScheme.groupHom (ν ≫ N.ξ) ≫ N.Q.inclusion)) ∧
  ∀ {F : Type u} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
    (N : NormChart (geometricTwist α) (geometricTwist θ)),
    N.WeylCompatibility → Descends N →
    ∀ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G, IsCentral ψ →
      ∀ t : rationalPoints (Gm (Spec (CommRingCat.of F))).toGrp,
        let bar := baseChangeBasePoint (toAlgebraicClosure F)
        let a := rationalPoints.map ψ t
        ∃ z : rationalPoints H, bar H z ∈ Subgroup.center (rationalPoints (geometricGroup H)) ∧
          (∃ s, N.sourceT s = bar G a ∧ N.targetT (N.ξPoints s) = bar H z) ∧
          ∀ δ p, a * p ∈ normFiber N (z * δ) ↔ p ∈ normFiber N δ

end Langlands.Endoscopy.MW
