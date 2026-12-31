import Langlands.Endoscopy.MW.DiagramApproximation
import Langlands.Endoscopy.MW.EndoscopicTwist

/-! # The closure criterion for correspondence of semisimple elements -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer RootCentre SpaceNorm
open Langlands.AlgebraicGeometry.PointTopology
universe u
attribute [local instance] SplitPinning.towerAffine

/-- In any rational left chart, correspondence of semisimple points is
membership in the closure of the regular matching pairs. -/
def DiagramClosureStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffine H.X.left]
    {α : G ≅ G} {θ : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) H}
    (N : NormChart ((baseChange (toAlgebraicClosure F)).mapIso α) θ)
    (S : EndoscopicSpace N.P α H) {ξ}, IsConnectedReductive G → IsConnectedReductive H →
    FiniteGeometricOuterOrder α → N.WeylCompatibility → (∀ σ, GaloisSquare N σ) →
    Restriction N.P N.Q (CommGroupScheme.groupHom N.ξ) ξ → S.IsInduced ξ →
    ∀ (T : TwistedSpace (rationalPoints H) S.Fixed), S.Restricts T →
    ∀ δ : S.Fixed, (∃! β, S.AtPoint δ β) ∧ ∀ β, S.AtPoint δ β →
    ∀ (b : rationalPoints H) (p : rationalPoints G),
      TwistedSemisimple β b → TwistedSemisimple α p →
      let : TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X
      let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
      Diagram N S (T.chart δ b) p ↔
        (b, p) ∈ closure {z : rationalPoints H × rationalPoints G | (T.chart δ z.1, z.2) ∈ D N S}

end Langlands.Endoscopy.MW
