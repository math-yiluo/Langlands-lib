import Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent

/-! # Right invariance of standard Levi Haar measures -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

/-- The hyperspecial volume-one Haar measures of the corresponding standard Levis
are right invariant. -/
def UnramifiedSimilitudeStandardLeviHaarUnimodular
    {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (E : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) : Prop :=
  ∀ P : StandardLeviShape E.base.unitary,
    (E.base.leviHaar P).IsMulRightInvariant ∧
    (E.upper.leviHaar (E.upperLeviShape P)).IsMulRightInvariant

end Langlands.BaseChange.Unitary
