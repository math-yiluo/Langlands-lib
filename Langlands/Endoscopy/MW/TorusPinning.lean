import Langlands.Endoscopy.MW.MatrixOuter
import Langlands.Endoscopy.MW.DualComparison

/-! # Recovering the pinned outer action from the dual torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo Parameter

/-- A matrix normalizer with the given based action on the dual torus
admits an inner correction implementing the full pinned action. -/
def TorusPinningStatement : Prop :=
  ∀ (D : BasedDatum.{0,0,0}) {n : ℕ} (R : MatrixRepresentation (complexDual D) (Fin n)),
    IsClosedSubgroup R → ∀ (g : ComplexGL n), g ∈ Subgroup.normalizer R.rationalMatrix.range →
    ∀ (a : basedAutomorphisms D.datum D.base),
      (∀ t : DualTorus D, g * R.rationalMatrix (dualSection D t) * g⁻¹ =
        R.rationalMatrix (dualSection D (dualAction D a.val t))) →
      ∃ y : rationalPoints (complexDual D),
        Implements R (R.rationalMatrix y * g) (dualPinnedAction D a)

end Langlands.Endoscopy.MW
