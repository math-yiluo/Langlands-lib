import Langlands.BaseChange.Unitary.SimilitudeSatake

/-! # Unimodularity of the unramified unitary similitude groups -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

attribute [local instance high] SimilitudeModel.borelMeasurableSpace

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

/-- The volume-one Haar measures on the base and scalar-extended similitude groups
are right invariant: both groups are unimodular. -/
def UnramifiedSimilitudeHaarUnimodular : Prop :=
  D.base.normalizedHaar.IsMulRightInvariant ∧ D.upper.normalizedHaar.IsMulRightInvariant

end Langlands.BaseChange.Unitary
