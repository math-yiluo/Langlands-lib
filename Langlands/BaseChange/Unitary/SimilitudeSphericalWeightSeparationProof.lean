import Langlands.BaseChange.Unitary.SimilitudeSphericalLabels
import Langlands.BaseChange.Unitary.SimilitudeSphericalSubrepresentationProof
import Langlands.BaseChange.Unitary.UnramifiedSimilitudeIrreducibilityProof

/-! # Separation of the spherical constituent for unramified similitudes -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- The inducing Jacquet weight separates the spherical constituent for the two
similitude groups and their standard Levis. -/
theorem unramifiedSimilitudeSphericalWeightSeparation
    {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n) :
    UnramifiedSimilitudeSphericalWeightSeparation D :=
  unramifiedSimilitudeSphericalWeightSeparation_of D
    (unramifiedSimilitudeSphericalSubrepresentation D)
    (unramifiedSimilitudeUnitaryPrincipalSeriesIrreducible D)

end Langlands.BaseChange.Unitary
