import Langlands.Endoscopy.MW.MatrixTriplet
import Langlands.Endoscopy.MW.DualFace
import Langlands.Endoscopy.MW.TwistedCentralizer
import Langlands.Endoscopy.Data.Out

/-! # Normal torus coordinates for the twisted L-group -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter

attribute [local instance] geometricAffine

/-- A single matrix chart with self-adjoint dual group and normal torus
coordinates, so every subset of the dual torus has star-stable commutant. -/
def StarChartStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) G) {W : Type} [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (T : Triplet d ρ), ∃ C : MatrixChart d ρ T.θ,
      IsClosed (C.L.group : Set (ComplexGL C.L.n × W)) ∧ C.L.toMatrixLGroup.IsReductiveModel ∧
      NoNormalUnipotents C.L.dual ∧ C.L.dual = C.R.rationalMatrix.range ∧
      ∀ t ∈ (C.R.restrict (dualTorusInclusion (pinningDatum d))).rationalMatrix.range,
        IsStarNormal t.val ∧ ∀ g : ComplexGL C.L.n, Commute g t → Commute (star g) t

end Langlands.Endoscopy.MW
