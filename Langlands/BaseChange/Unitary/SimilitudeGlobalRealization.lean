import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationProof
import Langlands.BaseChange.Unitary.SimilitudeFiniteWeakApproximationProof
import Langlands.BaseChange.Unitary.TotallyRealCyclicEtaleGlobalizationProof

/-! # Global realization for the field case of regular base change -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- Global realization with finite weak approximation and cyclic globalization supplied. -/
theorem similitudeGlobalRealization {F Q E : Type} [Field F] [CharZero F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [Field Q] [Algebra F Q] [CommRing E] [Algebra F E] :
    SimilitudeStableBaseChangeGlobalRealization (F := F) (Q := Q) (E := E) :=
  similitudeStableBaseChangeGlobalRealization (F := F) (Q := Q) (E := E)
    similitudeFiniteWeakApproximation totallyRealCyclicEtaleGlobalization

end Langlands.BaseChange.Unitary
