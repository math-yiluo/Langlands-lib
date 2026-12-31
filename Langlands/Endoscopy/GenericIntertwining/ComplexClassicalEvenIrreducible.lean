import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalBorelLevi
import Langlands.Representation.RealReductive.CompactInducingParameter

/-! # Irreducibility for unitary principal series of complex even special orthogonal groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC ClassicalForm Langlands.RealReductive

variable (m : ℕ)

/-- Irreducibility includes singular unitary inducing data and the split plane. -/
theorem evenPrincipalSeriesIrreducible :
    EvenPrincipalSeriesIrreducibleStatement m := by
  intro d hd
  let := evenSO_connectedSpace m
  exact (evenBorel m).pair.isIrreducible_complexPrincipalSeries
    (evenComplexStructure m)
    (evenBorel_minimal m) (evenBorel_zeroLevi_abelian m)
    (evenInducing m (dataCharacter d)) (continuous_evenInducing m _) (evenExponent m d)
    (evenExponent_re m d hd)

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
