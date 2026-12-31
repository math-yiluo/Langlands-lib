import Langlands.Endoscopy.MW.LeviNormOrigin
import Langlands.Endoscopy.MW.LeviPinnedTransport

/-! # The central translation of a pinned Levi origin -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

attribute [local instance] starActionBaseChangeAffine

/-- For a normalized embedding the discrepancy of the pinned origins belongs
to the center of the geometric Levi. -/
def LeviCentralOriginStatement : Prop :=
  ∀ {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} (A : LeviSpace θ) [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType A.M.X.hom]
    (p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair)
    (d : GaloisPinningData F (AlgebraicClosure F) G)
    (q : GaloisPinningData F (AlgebraicClosure F) A.M)
    (x : rationalPoints (geometricGroup G)) (s : q.toSplitPinning.torus ≅ d.toSplitPinning.torus),
    (∀ y : cocharacterLattice q.toSplitPinning.torus, y ≫ s.hom = p.push d q y) →
    IsPinnedLeviMap q.toSplitPinning d.toSplitPinning
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map A.m ≫ ((geometricGroup G).innerIso x).hom) s →
    let a := rationalPoints.map q.toSplitPinning.inclusion
    let b := rationalPoints.map d.toSplitPinning.inclusion
    let r := rationalPoints.map (CommGroupScheme.groupHom s.hom)
    (∀ t, A.normInclusion.linear (a t) = x⁻¹ * b (r t) * x) ∧
    ∀ (e : rationalPoints (geometricGroup A.M)) (E : rationalPoints (geometricGroup G)),
      (q.toSplitPinning.isoOfBasedRootDatumAut (pinnedTwist q A.origin.actM)).groupIso =
        adjointAt (geometricTwist A.origin.actM) e →
      (d.toSplitPinning.isoOfBasedRootDatumAut (pinnedTwist d θ)).groupIso =
        adjointAt (geometricTwist θ) E →
      ∃ t, a t ∈ Subgroup.center (rationalPoints (geometricGroup A.M)) ∧
        A.normInclusion.geometric e = (rationalTwist (geometricTwist θ)).conj x (b (r t) * E)

end Langlands.Endoscopy.MW
