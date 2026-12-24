import Langlands.Endoscopy.MW.KDual
import Langlands.Endoscopy.MW.MatrixCentre

/-! # Common matrix endoscopic data on a real K-triplet -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
open LocalDuality Parameter Weil.Archimedean

attribute [local instance] componentAffine componentFiniteType geometricAffine

/-- Fixed coordinates for the matrix endoscopic data. The Weil section is
included so that the chosen splitting agrees as well. -/
structure RealMatrixModel where
  L : Data.TwistedMatrixLGroup RealWeil
  σ : RealWeil →* ComplexGL L.n
  a : RealWeil → ComplexGL L.n

/-- Matrix endoscopic data in the common coordinates. -/
abbrev RealMatrixModel.Datum (M : RealMatrixModel) := Data.EndoscopicDatum M.L M.a

/-- Extract the matrix group, section and cocycle at a component. -/
def MatrixChart.realModel {X : Component ℝ} {p : ComponentPin X} {θ : X.G ≅ X.G}
    (C : MatrixChart p realWeilProjection θ) (a : WeilCocycles p realWeilProjection) :
    RealMatrixModel := ⟨C.L, C.σ, C.matrixCocycle a⟩

/-- Transport the representation by the pinned comparison and the central
representative by precomposition on the coweight lattice. The group with
its twist, the section and the matrix cocycle agree on every component. -/
def KTriplet.CommonCoordinates (A : KTriplet)
    (C : MatrixChart A.p realWeilProjection (A.space.θ A.i))
    (a : WeilCocycles A.p realWeilProjection) : Prop :=
  Data.IsCocycle C.L.toMatrixLGroup (C.matrixCocycle a) ∧
  ∀ E : A.space.ClassTransport, A.space.TransportsClasses E →
    ∀ j (q : ComponentPin (A.space.family.component j)),
      ∃ (f : A.space.DualLift A.i j A.p q) (D : MatrixChart q realWeilProjection (A.space.θ j))
        (b : WeilCocycles q realWeilProjection),
        HEq D.R (C.R.restrict f.pin.groupIso.inv) ∧
        centralClass _ _ b = E A.i j A.p q A.T.a ∧
        (∀ w y, (b.val w).val (ofAdd y) = (a.val w).val
          (ofAdd ((A.space.pinnedComparison j A.i q A.p).coweightMap y))) ∧
        D.realModel b = C.realModel a

/-- The common coordinates exist, and can be obtained starting with any
chart at the specified component and any representative of the class. -/
def KMatrixStatement : Prop :=
  ∀ A : KTriplet,
    (∃ (C : MatrixChart A.p realWeilProjection (A.space.θ A.i))
        (a : WeilCocycles A.p realWeilProjection), A.T.Represents a ∧
      IsClosed (C.L.group : Set (ComplexGL C.L.n × RealWeil)) ∧
      C.L.toMatrixLGroup.Algebraic ∧ A.CommonCoordinates C a) ∧
    ∀ (C : MatrixChart A.p realWeilProjection (A.space.θ A.i))
      (a : WeilCocycles A.p realWeilProjection), A.T.Represents a → A.CommonCoordinates C a

end Langlands.Endoscopy.MW
