import Langlands.Global.NumberFieldAlmostAllLocalPoints
import Langlands.Global.GeometricAdeleLifting

/-! # Local and adelic solubility of smooth geometrically connected schemes -/

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.Singular

universe u

/-- The existence of a point at every place guarantees an adelic point,
without prescribing the components of that point. -/
def AdelicSolubilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (X : Over (Spec (CommRingCat.of F)))
    [Smooth X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [GeometricallyConnected X.hom],
    Nonempty (RingPoint F X (Adeles F)) ↔
      ∀ v : Place F, Nonempty (RingPoint F X (placeCompletion F v))

end Langlands.Stabilization.Singular
