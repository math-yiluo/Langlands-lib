import Langlands.Endoscopy.MW.LeviFixedDescent
import Langlands.Endoscopy.MW.MatrixCorrespondence
import Langlands.Endoscopy.MW.MatrixLevi

/-! # Induced spaces for prescribed pinned matrix models -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality Data Parameter TransferFactor SimultaneousTransfer
open GaloisPointComparison RootCentre TwistedTransferFactor CentralFibre SpaceNorm
attribute [local instance] geometricAffine
set_option maxHeartbeats 800000

/-- A realization of the norm by an induced space, with the class map,
Galois compatibility and rational diagrams at its fixed points. -/
def SpaceNorm.Realization {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G}
    (N : NormChart (geometricTwist α) (Iso.refl (geometricGroup H)))
    (U : EndoscopicSpace N.P α H) : Prop :=
  N.WeylCompatibility ∧ (∀ σ, GaloisSquare N σ) ∧ Independent N U ∧ Equivariant N U ∧
  (∃ ξ : Subgroup.center (SpaceGroup (AlgebraicClosure F) G) →*
      Subgroup.center (SpaceGroup (AlgebraicClosure F) H),
    Restriction N.P N.Q (CommGroupScheme.groupHom N.ξ) ξ ∧ U.IsInduced ξ) ∧
  (∃ φ : SpaceGroup (AlgebraicClosure F) H ≃ U.Points,
    Coordinates N U φ ∧ ClassMap N U φ) ∧ (Nonempty U.Fixed ↔ ∃ V, U.Restricts V) ∧
  ∀ x : U.Fixed, ∃ (β : H ≅ H) (D : NormData α β),
    U.AtPoint x β ∧ GeometricallyInner β ∧ AtFixed N U x β D ∧ LeviNorm.Descends D.chart

/-- Supply the realization for each norm of the specified model, so that
the model can be chosen compatibly with an inclusion of Levi groups. -/
def LeviInducedNormStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W] {ρ : W →ₜ* Gal(AlgebraicClosure F/F)}
    (C : MatrixChart d ρ θ) {a : W → ComplexGL C.L.n} (D : EndoscopicDatum C.L a)
    (h : GaloisPinningData F (AlgebraicClosure F) H)
    (S : MatrixRepresentation (DualGroup h) (Fin C.L.n)),
    DenseRange ρ → FiniteGeometricOuterOrder θ →
    PinnedMatrixModel (F := F) (K := AlgebraicClosure F) { group := H, pin := h }
      ρ.toMonoidHom D.group S →
    ∀ M : MatrixNorm C D h S, ∃ U, Realization M.aligned.N.chart U

end Langlands.Endoscopy.MW
