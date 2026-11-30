import Langlands.Correspondence.Laumon.NearbyGenericFibreLift
import Langlands.Correspondence.Laumon.NearbyGenericFibreIso
import Langlands.Correspondence.Laumon.NearbyGenericFibreGalois
import Langlands.Correspondence.Laumon.NearbyGenericFibreSpecialization
import Langlands.Correspondence.Laumon.NearbyGenericFibreCoefficients

/-!
# Nearby cycles with an algebraically closed generic field: the proof

The theorem `nearbyGenericFibreComparison_spec` proves `NearbyGenericFibreComparisonStatement`
from the five theorems that prove its clauses.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The nearby cycles formed with `Ω_s` and with `Ω_a` are identified by the invertible
generic-fibre comparison, compatibly with the lifted Galois actions, specialization and changes
of coefficients; every arithmetic automorphism of `Ω_s` has a unique lift to `Ω_a`. -/
theorem nearbyGenericFibreComparison_spec : NearbyGenericFibreComparisonStatement.{u} :=
  fun _ _ => ⟨existsUnique_algebraicGenericClosure_lift, fun Λ _ _ _ _ ι _ f =>
    ⟨isIso_nearbyGenericFibreComparison ι f Λ, nearbyGenericFibreComparison_action f Λ,
      chartSpecialization_comp_nearbyGenericFibreComparison Λ f,
      fun Λ' _ _ a _ K => nearbyGenericFibreComparison_extendScalars Λ f Λ' a K⟩⟩

end Langlands.Henniart.Laumon
