import Langlands.Endoscopy.MW.RationalDiagram
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints

/-! # Approximation of a diagram by regular matching pairs -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer RootCentre SpaceNorm
open Langlands.AlgebraicGeometry.PointTopology
universe u
attribute [local instance] SplitPinning.towerAffine

/-- Use the product of the rational point topologies in any left chart of
    the target space. Every pair joined by a diagram is in the closure of D. -/
def DiagramApproximationStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffine H.X.left]
    {α : G ≅ G} {θ : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) H}
    (N : NormChart ((baseChange (toAlgebraicClosure F)).mapIso α) θ)
    (S : EndoscopicSpace N.P α H) {ξ}, FiniteGeometricOuterOrder α →
    Restriction N.P N.Q (CommGroupScheme.groupHom N.ξ) ξ → S.IsInduced ξ →
    ∀ (T : TwistedSpace (rationalPoints H) S.Fixed), S.Restricts T →
    ∀ (δ : S.Fixed) (b : rationalPoints H) (p : rationalPoints G),
      Diagram N S (T.chart δ b) p →
      let : TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X
      let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
      (b, p) ∈ closure {z : rationalPoints H × rationalPoints G | (T.chart δ z.1, z.2) ∈ D N S}

end Langlands.Endoscopy.MW
