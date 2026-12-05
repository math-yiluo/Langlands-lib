import Langlands.Automorphic.CuspidalBandMixedWhittakerUniqueness
import Langlands.Representation.Archimedean.UnitaryWhittakerMultiplicityOneProof

/-! # Mixed Whittaker uniqueness on the cuspidal band completions -/

set_option autoImplicit false

namespace Langlands.Automorphic

/-- Whittaker uniqueness for the actual mixed smooth band completions of
unitary-center cuspidal operator realizations, obtained from the local
continuous unitary archimedean Whittaker multiplicity one. -/
theorem cuspidalBandMixedWhittakerUniqueness : CuspidalBandMixedWhittakerUniquenessStatement :=
  cuspidalBandMixedWhittakerUniquenessFromLocal Langlands.Archimedean.unitaryWhittakerMultiplicityOne

end Langlands.Automorphic
