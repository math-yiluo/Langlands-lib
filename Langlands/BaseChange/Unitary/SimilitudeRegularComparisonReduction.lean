import Langlands.BaseChange.Unitary.SimilitudeIsolatingTestsExist
import Langlands.BaseChange.Unitary.SimilitudeProjectedTraceDecomposition

open NumberField
open _root_.Algebra

namespace Langlands.BaseChange.Unitary

/-- The field-case reduction with the isolating tests and projected
expansion supplied separately. -/
def SimilitudeRegularComparisonReduction {F : Type} [Field F] [CharZero F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] : Prop :=
  (∀ (k M L B : Type) [Field k] [NumberField k] [IsTotallyReal k]
    [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
    [Field L] [NumberField L] [IsTotallyReal L] [Algebra k L] [FiniteDimensional k L]
    [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
    (n : ℕ) [NeZero n] (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)
    (D : SimilitudeStableBaseChangeGlobalDatum k M L B n E.degree)
    (C : SimilitudeRealizationCharts D E),
    SimilitudeIsolatingTestsExist D E C ∧ SimilitudeProjectedTraceDecomposition D E C) →
  UnramifiedSimilitudeRegularFundamentalLemmaOfGlobalComparison (F := F)

end Langlands.BaseChange.Unitary
