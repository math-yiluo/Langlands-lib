import Langlands.Endoscopy.MW.LeviCentralOrigin
import Langlands.Endoscopy.MW.StarCorrection

/-! # Comparing the Galois corrections of Levi and ambient pinnings -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison CentralFibre SimultaneousTransfer

attribute [local instance] starActionBaseChangeAffine

/-- After transport by `x`, the correction on the Levi differs from the
ambient one by a point of the pinned ambient torus. -/
def LeviCorrectionStatement : Prop :=
  ∀ {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} (A : LeviSpace θ) [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType A.M.X.hom]
    (p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair)
    (d : GaloisPinningData F (AlgebraicClosure F) G)
    (q : GaloisPinningData F (AlgebraicClosure F) A.M)
    (x : rationalPoints (geometricGroup G)) (s : q.toSplitPinning.torus ≅ d.toSplitPinning.torus),
    (∀ y : cocharacterLattice q.toSplitPinning.torus, y ≫ s.hom = p.push d q y) →
    (∀ t, A.normInclusion.linear (rationalPoints.map q.toSplitPinning.inclusion t) =
      x⁻¹ * rationalPoints.map d.toSplitPinning.inclusion
        (rationalPoints.map (CommGroupScheme.groupHom s.hom) t) * x) →
    ∀ σ : Gal(AlgebraicClosure F/F),
      ∃ v w u, IsCorrection q.toSplitPinning σ v ∧ IsCorrection d.toSplitPinning σ w ∧
        x * A.normInclusion.linear v = rationalPoints.map d.toSplitPinning.inclusion u * w *
          rationalConjugate F (AlgebraicClosure F) G σ x

end Langlands.Endoscopy.MW
