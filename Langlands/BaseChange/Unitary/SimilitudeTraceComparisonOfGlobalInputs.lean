import Langlands.BaseChange.Unitary.SimilitudeGlobalComparison

/-! # Trace comparison from global inputs -/

set_option autoImplicit false

open NumberField
open _root_.Algebra

namespace Langlands.BaseChange.Unitary

/-- The trace comparison follows from the test construction, the adelic norm
fibre count, and the geometric comparison for the same global datum. -/
def SimilitudeTraceComparisonOfGlobalInputs
    {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
    [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
    [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
    [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
    (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l) : Prop :=
  SimilitudeStableBaseChangeGlobalTests D →
    SimilitudeAdelicNormFibreCount D →
    SimilitudeStableBaseChangeGeometricComparison D →
    SimilitudeStableBaseChangeTraceComparison D

end Langlands.BaseChange.Unitary
