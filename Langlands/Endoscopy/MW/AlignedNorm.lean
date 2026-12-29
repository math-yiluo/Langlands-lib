import Langlands.Endoscopy.MW.LatticeNorm
import Langlands.Endoscopy.MW.DualTwist
import Langlands.Endoscopy.TwistedTransferFactor.DualChart
import Langlands.GroupScheme.MatrixRepresentationRationalPoints

/-! # Norm coordinates from aligned maximal tori of the complex dual groups -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality Data Parameter GaloisPointComparison
universe u

attribute [local instance] SplitPinning.towerAffine

/-- A matrix representation of the complex torus with character lattice `D.Y`. -/
abbrev TorusMatrix (D : BasedDatum.{0,0,0}) (n : ℕ) :=
  MatrixRepresentation (Tk (X := D.Y) ℂ).toGrp (Fin n)

/-- The matrix of a dual point expressed in cocharacter coordinates. -/
def TorusMatrix.atPoint {D : BasedDatum.{0,0,0}} {n : ℕ} (A : TorusMatrix D n)
    (t : DualTorus D) : ComplexGL n := A.rationalMatrix (dualTorusSections D t)

/-- The actual torus inclusion and lattice norm with the same integral map,
including the two point formulas of the twisted transfer factor. -/
structure AlignedNorm {F : Type} [Field F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) G)
    (d' : GaloisPinningData F (AlgebraicClosure F) H) (θ : G ≅ G)
    {n : ℕ} (A : TorusMatrix (pinningDatum d) n) (B : TorusMatrix (pinningDatum d') n) where
  j : Tk (X := (pinningDatum d').Y) ℂ ⟶ Tk (X := (pinningDatum d).Y) ℂ
  closed : IsClosedSubgroup (CommGroupScheme.groupHom j)
  represents : CommGroupScheme.groupHom j ≫ A = B
  N : LatticeNorm d.toSplitPinning d'.toSplitPinning
    ((baseChange (baseMap F (AlgebraicClosure F))).mapIso θ)
  action : N.a = d.toSplitPinning.isoOfBasedRootDatumAut (pinnedTwist d θ)
  push : ∀ χ, cocharEquiv ℂ (pinningDatum d).datum.flip (N.f χ) =
    cocharEquiv ℂ (pinningDatum d').datum.flip χ ≫ j
  compatible : ∀ t, B.atPoint t = A.atPoint (TwistedTransferFactor.pullDual N.chart.ξ t)
  twist : ∀ t, dualAction (pinningDatum d) ((pinnedTwist d θ)⁻¹).val t =
    TwistedTransferFactor.pullDual N.a.torusIso.hom t

/-- Construct the norm in aligned coordinates from intersection of the matrix
tori and the action of the endoscopic element. -/
def AlignedNormStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) G)
    (d' : GaloisPinningData F (AlgebraicClosure F) H) (θ : G ≅ G)
    {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    (A : TorusMatrix (pinningDatum d) L.n) (B : TorusMatrix (pinningDatum d') L.n),
    IsClosedSubgroup A → IsClosedSubgroup B → A.rationalMatrix.range ≤ L.dual →
    B.rationalMatrix.range = A.rationalMatrix.range ⊓ D.dual →
    (∀ t, D.s * A.atPoint t * D.s⁻¹ =
      A.atPoint (dualAction (pinningDatum d) ((pinnedTwist d θ)⁻¹).val t)) →
    Nonempty (AlignedNorm d d' θ A B)

end Langlands.Endoscopy.MW
