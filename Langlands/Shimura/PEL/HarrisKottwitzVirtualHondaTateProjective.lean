import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.StdBasis

/-! # Base change of the endomorphism algebra of a projective module -/

set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- The canonical map to endomorphisms after extension of scalars is an
isomorphism for a finite projective module. -/
def VirtualProjectiveEndStatement (B W V : Type) [CommRing B] [CommRing W]
    [Algebra B W] [AddCommGroup V] [Module B V] [Module.Finite B V]
    [Module.Projective B V] : Prop :=
  Function.Bijective (LinearMap.tensorProductEnd B W V)

end Langlands.Shimura.PEL.KottwitzPointCount
