import Langlands.Endoscopy.MW.AdaptedDual
import Langlands.Endoscopy.MW.LeviNorm

/-! # Geometric transport of the source torus of a Levi norm -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer GaloisPointComparison

attribute [local instance] starActionBaseChangeAffine

/-- The cocharacter transport for the Levi chart comes from conjugating the
embedded geometric torus in the ambient group. -/
def LeviTorusTransportStatement : Prop :=
  ∀ {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} (A : LeviSpace θ) [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom]
    (p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair)
    (d : GaloisPinningData F (AlgebraicClosure F) G)
    (q : GaloisPinningData F (AlgebraicClosure F) A.M),
    ∃ (x : rationalPoints (geometricGroup G)) (s : q.toSplitPinning.torus ≅ d.toSplitPinning.torus),
      (∀ y : cocharacterLattice q.toSplitPinning.torus, y ≫ s.hom = p.push d q y) ∧
      q.toSplitPinning.inclusion ≫ (GroupScheme.baseChange (toAlgebraicClosure F)).map A.m ≫
          ((geometricGroup G).innerIso x).hom =
        CommGroupScheme.groupHom s.hom ≫ d.toSplitPinning.inclusion ∧
      ∀ t, A.normInclusion.linear (rationalPoints.map q.toSplitPinning.inclusion t) =
        x⁻¹ * rationalPoints.map d.toSplitPinning.inclusion
          (rationalPoints.map (CommGroupScheme.groupHom s.hom) t) * x

end Langlands.Endoscopy.MW
