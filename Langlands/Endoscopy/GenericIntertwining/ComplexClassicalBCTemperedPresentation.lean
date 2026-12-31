import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalBCTemperedEmbedding
import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalBCIrreducible

/-! # Unitary principal series presentations in complex types B and C -/

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC

universe w

/-- Every irreducible unitary tempered representation of the complex split
symplectic or odd special orthogonal group is a unitary principal series. -/
theorem bcTemperedPresentation (b : Family) (n : ℕ) :
    BCTemperedPresentationStatement.{w} b n :=
  bcTemperedPresentation_of_irreducible b n (bcPrincipalSeriesIrreducible b n)

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
