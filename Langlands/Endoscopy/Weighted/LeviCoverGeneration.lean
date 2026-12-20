import Langlands.Endoscopy.Weighted.CentralProjection.ClassPartition
import Langlands.GroupScheme.SimplyConnected.DerivedCover
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.Rational.TorusCentralizer

/-! # Rational generation by a Levi and the ambient covering image -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme CentralProjection
open scoped _root_.CategoryTheory.MonObj

universe u

/-- The rational preimage, normality and generation identities for the
double quotient of a Levi in an ambient simply connected cover. -/
def LeviCoverGenerationStatement : Prop :=
  ∀ {F : Type u} [Field F]
    {G D C R P : GroupScheme (Spec (CommRingCat.of F))}
    (d : D ⟶ G) (π : C ⟶ D), IsSimplyConnectedDerivedCover d π →
    ∀ {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ G), IsSplitSubtorus a →
    ∀ (i : R ⟶ G) (j : P ⟶ C) (f : P ⟶ R),
    (torusCentralizer a).IsRepresentedBy i → IsClosedSubgroup j →
    j ≫ π ≫ d = f ≫ i →
    SubgroupFunctor.range j = (SubgroupFunctor.range i).comap (π ≫ d) →
    let J := rationalPoints.map (π ≫ d)
    let r := rationalPoints.map i
    J.range.Normal ∧ (rationalPoints.map f).range = J.range.comap r ∧
      (∀ g : rationalPoints G, ∃ c : rationalPoints C, ∃ x : rationalPoints R,
        g = J c * r x) ∧ GeneratesModuloCover J r.range

end Langlands.Endoscopy.Weighted
