import Langlands.Endoscopy.MW.LeviTorusTransport

/-! # Comparing the pinned twisted origins of two Levi-related norm charts -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer GaloisPointComparison

attribute [local instance] starActionBaseChangeAffine

/-- For any geometric realization of the cocharacter transport by a conjugator,
the two pinned twisted origins differ by a unique translation on the ambient torus. -/
def LeviNormOriginStatement : Prop :=
  ∀ {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} (A : LeviSpace θ) [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType A.M.X.hom]
    (p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair)
    (d : GaloisPinningData F (AlgebraicClosure F) G)
    (q : GaloisPinningData F (AlgebraicClosure F) A.M)
    (x : rationalPoints (geometricGroup G)) (s : q.toSplitPinning.torus ≅ d.toSplitPinning.torus),
    (∀ y : cocharacterLattice q.toSplitPinning.torus, y ≫ s.hom = p.push d q y) →
    q.toSplitPinning.inclusion ≫ (GroupScheme.baseChange (toAlgebraicClosure F)).map A.m ≫
        ((geometricGroup G).innerIso x).hom =
      CommGroupScheme.groupHom s.hom ≫ d.toSplitPinning.inclusion →
    ∀ (e : rationalPoints (geometricGroup A.M)) (E : rationalPoints (geometricGroup G)),
      (q.toSplitPinning.isoOfBasedRootDatumAut (pinnedTwist q A.origin.actM)).groupIso =
        adjointAt (geometricTwist A.origin.actM) e →
      (d.toSplitPinning.isoOfBasedRootDatumAut (pinnedTwist d θ)).groupIso =
        adjointAt (geometricTwist θ) E →
      ∃! u : rationalPoints d.toSplitPinning.torus.toGrp,
        A.normInclusion.geometric e = (rationalTwist (geometricTwist θ)).conj x
          (rationalPoints.map d.toSplitPinning.inclusion u * E)

end Langlands.Endoscopy.MW
