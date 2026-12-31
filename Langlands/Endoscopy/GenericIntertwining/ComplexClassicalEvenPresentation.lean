import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalEvenEmbedding
import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalEvenIrreducible

/-! # Tempered presentation for complex even special orthogonal groups -/

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

universe w

/-- Every irreducible unitary tempered representation of `SO_{2m+2}(ℂ)` is unitarily
equivalent to a normalized principal series induced from unitary torus characters. -/
theorem evenTemperedPresentation (m : ℕ) : EvenTemperedPresentationStatement.{w} m :=
  evenTemperedPresentation_of_irreducible m (evenPrincipalSeriesIrreducible m)

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
