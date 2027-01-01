import Langlands.Endoscopy.MW.LeviNorm
import Langlands.Endoscopy.MW.NormGalois
import Langlands.Endoscopy.MW.PointNorm

/-! # Galois descent of the norm diagram at a fixed point -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer SpaceNorm LeviNorm

attribute [local instance] SplitPinning.towerAffine

/-- A Galois square on geometric points yields full diagram descent
in every norm chart based at a fixed point of the induced space. -/
def LeviFixedDescentStatement : Prop :=
  ∀ {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G}
    (N : NormChart (geometricTwist α) (Iso.refl (geometricGroup H)))
    (T : EndoscopicSpace N.P α H) {ξ},
    T.IsInduced ξ → Independent N T → (∀ σ, GaloisSquare N σ) →
    ∀ (a : T.Fixed) (θ : H ≅ H) (D : NormData α θ), AtFixed N T a θ D → Descends D.chart

end Langlands.Endoscopy.MW
