import Langlands.Endoscopy.MW.MatrixCentre
import Langlands.Endoscopy.MW.EndoscopicDescent
import Langlands.Endoscopy.MW.MatrixNorm
import Langlands.Endoscopy.MW.NormGalois
import Langlands.Endoscopy.MW.PointNorm

/-! # Endoscopic class correspondence in a matrix realization of a triplet -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality Data Parameter TransferFactor SimultaneousTransfer
open GaloisPointComparison RootCentre TwistedTransferFactor CentralFibre SpaceNorm
attribute [local instance] geometricAffine

/-- Construct a matrix chart and, for every endoscopic datum attached to a
representative of the triplet class, the quasi-split group, the geometric
endoscopic space and the equivariant class map. Rational norm data result
at every fixed point of the endoscopic space. -/
def MatrixCorrespondenceStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) G)
    {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)),
    FiniteWeilDescent ρ → DenseRange ρ → ∀ T : Triplet d ρ,
    ∃ C : MatrixChart d ρ T.θ, IsClosed (C.L.group : Set (ComplexGL C.L.n × W)) ∧
      (∃ a, T.Represents a) ∧
      ∀ (a : WeilCocycles d ρ), T.Represents a →
      ∀ D : EndoscopicDatum C.L (C.matrixCocycle a),
      ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom H.X.hom)
        (_ : LocallyOfFiniteType H.X.hom), IsQuasiSplit H ∧
        (∃ d' : GaloisPinningData F (AlgebraicClosure F) H, IsRationalSplitting d') ∧
        ∀ d' : GaloisPinningData F (AlgebraicClosure F) H,
        ∃ S : MatrixRepresentation (DualGroup d') (Fin C.L.n),
          IsClosedSubgroup S ∧ S.rationalMatrix.range = D.dual ∧
          (∀ w, ∃ g, (g, w) ∈ D.group ∧
            Implements S g (dualPinnedAction (pinningDatum d') (pinningStar d' (ρ w)))) ∧
          Nonempty (MatrixNorm C D d' S) ∧
          ∀ M : MatrixNorm C D d' S,
            let N := M.aligned.N.chart
            N.WeylCompatibility ∧ (∀ σ, GaloisSquare N σ) ∧
            ∃ (ξ : Subgroup.center (SpaceGroup (AlgebraicClosure F) G) →*
                Subgroup.center (SpaceGroup (AlgebraicClosure F) H))
              (U : EndoscopicSpace N.P T.θ H) (φ : SpaceGroup (AlgebraicClosure F) H ≃ U.Points),
              Restriction N.P N.Q (CommGroupScheme.groupHom N.ξ) ξ ∧ U.IsInduced ξ ∧
              Independent N U ∧ Coordinates N U φ ∧ ClassMap N U φ ∧ Equivariant N U ∧
              (Nonempty U.Fixed ↔ ∃ V, U.Restricts V) ∧
              ∀ x : U.Fixed, ∃ (β : H ≅ H) (E : NormData T.θ β),
                U.AtPoint x β ∧ GeometricallyInner β ∧ AtFixed N U x β E

end Langlands.Endoscopy.MW
