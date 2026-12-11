import Langlands.BaseChange.Unitary.SimilitudeGlobalDatum
import Langlands.BaseChange.Unitary.SimilitudeFiniteWeakApproximationStatement
import Langlands.BaseChange.Unitary.TotallyRealCyclicEtaleGlobalizationStatement

/-!
# Reduction of global realization for unitary similitudes

Weak approximation for second-kind similitudes and totally real cyclic étale
globalization imply the global realization assertion.
-/

namespace Langlands.BaseChange.Unitary

/-- The two arithmetic and approximation inputs suffice for global realization
of an unramified unitary similitude datum. -/
def SimilitudeStableBaseChangeGlobalRealizationReductionStatement
    {F Q E : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [Field Q] [Algebra F Q] [CommRing E] [Algebra F E] : Prop :=
  SimilitudeFiniteWeakApproximationStatement →
    TotallyRealCyclicEtaleGlobalizationStatement →
      SimilitudeStableBaseChangeGlobalRealization (F := F) (Q := Q) (E := E)

end Langlands.BaseChange.Unitary
