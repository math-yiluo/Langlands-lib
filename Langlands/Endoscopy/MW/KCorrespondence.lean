import Langlands.Endoscopy.MW.KMatrix
import Langlands.Endoscopy.MW.KSpacePairs
import Langlands.Endoscopy.MW.MatrixCorrespondence

/-! # Endoscopic correspondence of a real K-triplet -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality Parameter TransferFactor SimultaneousTransfer
open RootCentre SpaceNorm Weil.Archimedean
attribute [local instance] componentAffine componentFiniteType geometricAffine
set_option maxHeartbeats 1200000

/-- A common target and its tagged real pairs, starting with a K-triplet
and a datum in the common matrix coordinates. -/
def KCorrespondenceStatement : Prop :=
  ∀ A : KTriplet,
    ∃ C : MatrixChart A.p realWeilProjection (A.space.θ A.i),
      IsClosed (C.L.group : Set (ComplexGL C.L.n × RealWeil)) ∧
      (∃ a, A.T.Represents a) ∧
      ∀ a, A.T.Represents a → A.CommonCoordinates C a ∧
      ∀ D : (C.realModel a).Datum,
      ∃ (H : GroupScheme (Spec (CommRingCat.of ℝ))) (_ : IsAffineHom H.X.hom)
        (_ : LocallyOfFiniteType H.X.hom), IsQuasiSplit H ∧
      ∃ (d' : GaloisPinningData ℝ (AlgebraicClosure ℝ) H)
        (S : MatrixRepresentation (DualGroup d') (Fin C.L.n))
        (M : MatrixNorm C D d' S),
        IsRationalSplitting d' ∧ IsClosedSubgroup S ∧ S.rationalMatrix.range = D.dual ∧
        (∀ w, ∃ g, (g, w) ∈ D.group ∧
          Implements S g (dualPinnedAction (pinningDatum d') (pinningStar d' (realWeilProjection w)))) ∧
        let N := M.aligned.N.chart
        ∃ (ξ : Subgroup.center (SpaceGroup (AlgebraicClosure ℝ)
            (A.space.family.component A.i).G) →* Subgroup.center (SpaceGroup (AlgebraicClosure ℝ) H))
          (U : EndoscopicSpace N.P (A.space.θ A.i) H) (φ : SpaceGroup (AlgebraicClosure ℝ) H ≃ U.Points),
          Restriction N.P N.Q (CommGroupScheme.groupHom N.ξ) ξ ∧ U.IsInduced ξ ∧
          Coordinates N U φ ∧ ClassMap N U φ ∧ Equivariant N U ∧
          (∀ δ p q, A.space.Stable p q →
            (A.space.SpaceMatches A.i N U δ p ↔ A.space.SpaceMatches A.i N U δ q)) ∧
          ∀ x : U.Fixed, ∃ (T : TwistedSpace (rationalPoints H) U.Fixed) (β : H ≅ H)
            (E : NormData (A.space.θ A.i) β) (L : ∀ j, NormData (A.space.θ j) β),
            U.Restricts T ∧ U.AtPoint x β ∧ AtFixed N U x β E ∧
            (∀ j, NormTransport.Carries (A.space.comparison j A.i) (A.space.shiftPoint j A.i)
              E.chart (L j).chart) ∧
            ∃ e : (Σ j, ChartPairs (L j)) ≃ A.space.SpacePairs A.i N U,
              ∀ j (z : ChartPairs (L j)), (e ⟨j, z⟩).val = (T.chart x z.val.1, ⟨j, z.val.2⟩)

end Langlands.Endoscopy.MW
