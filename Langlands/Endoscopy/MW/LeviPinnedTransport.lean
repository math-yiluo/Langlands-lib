import Langlands.Endoscopy.MW.LeviTorusTransport
import Langlands.Endoscopy.MW.PinnedRestriction

/-! # Inner normalization of the geometric Levi embedding on root vectors -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

attribute [local instance] starActionBaseChangeAffine

/-- A torus-compatible map identifying a subset of the pinned simple root
vectors and detecting restrictions of pinned automorphisms. -/
def IsPinnedLeviMap {k : Type} [Field k] {M G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom M.X.hom] [IsAffineHom G.X.hom] (P : SplitPinning M) (Q : SplitPinning G)
    (j : M ⟶ G) (s : P.torus ≅ Q.torus) : Prop :=
  P.inclusion ≫ j = CommGroupScheme.groupHom s.hom ≫ Q.inclusion ∧
  (∃ f : P.base.support → Q.base.support, ∀ a,
    s.inv ≫ P.rootDatum.root a.val = Q.rootDatum.root (f a).val ∧
    Lie.targetMapLinear j (CommRingCat.of k) (P.pinning.rootVector a) =
      Q.pinning.rootVector (f a)) ∧
  ∀ (u : P.basedRootDatumAut) (v : Q.basedRootDatumAut) (c : M ≅ M),
    c.hom ≫ j = j ≫ (Q.basedRootDatumAutLift v).asIso.hom →
    P.inclusion ≫ c.hom = P.inclusion ≫ (P.basedRootDatumAutLift u).asIso.hom →
    c = (P.basedRootDatumAutLift u).asIso

/-- Choose the geometric conjugator so the Levi embedding also preserves
simple root vectors for the supplied pinnings. -/
def LeviPinnedTransportStatement : Prop :=
  ∀ {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} (A : LeviSpace θ) [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair)
    (d : GaloisPinningData F (AlgebraicClosure F) G)
    (q : GaloisPinningData F (AlgebraicClosure F) A.M),
    ∃ (x : rationalPoints (geometricGroup G)) (s : q.toSplitPinning.torus ≅ d.toSplitPinning.torus),
      (∀ y : cocharacterLattice q.toSplitPinning.torus, y ≫ s.hom = p.push d q y) ∧
      IsPinnedLeviMap q.toSplitPinning d.toSplitPinning
        ((GroupScheme.baseChange (toAlgebraicClosure F)).map A.m ≫ ((geometricGroup G).innerIso x).hom) s

end Langlands.Endoscopy.MW
