import Langlands.Stabilization.Descent.ParticularInclusion

/-! # Particular source charts at the prescribed places of MW VII.9.7 -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 2500000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients ParticularInclusion
open Endoscopy.LocalDuality Endoscopy.TransferFactor Endoscopy.SimultaneousTransfer
open Endoscopy.MW

/-- A global rational splitting with a rational change of origin, and a matrix
presentation normalized on the star kernel, give all the source charts and
ambient inertia normalization at the original level. -/
def ParticularChartsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} (A : Input F V),
    let X := A.X
    letI := X.group.reductive.isAffineHom
    letI := X.group.reductive.smooth
    ∀ (d : GaloisPinningData F (AlgebraicClosure F) X.group.G), IsRationalSplitting d →
    ∀ (a : rationalPoints X.group.G) (s : d.toSplitPinning.Iso d.toSplitPinning),
    s.groupIso = (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso (adjointAt X.twist a) →
    ∀ (C : MatrixChart d X.base.projection X.twist), C.L = X.L →
    (∀ w, pinningStar d (X.base.projection w) = 1 → C.σ w = 1) →
    Normalized X V ∧ ∀ D : X.Datum, ParticularInclusion.Charts X D

end Langlands.Stabilization.Descent
