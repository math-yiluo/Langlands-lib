import Mathlib.RingTheory.Artinian.Module
import Mathlib.Algebra.Module.LinearMap.End

/-! # Comparing modules by their endomorphism spaces -/

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- Over a reduced commutative Artinian ring the existence of a linear
injection on endomorphism spaces implies an injection on finite modules. -/
def VirtualEndEmbeddingStatement {B U V : Type} [CommRing B] [IsArtinianRing B] [IsReduced B]
    [AddCommGroup U] [Module B U] [Module.Finite B U]
    [AddCommGroup V] [Module B V] [Module.Finite B V]
    (f : Module.End B U →ₗ[B] Module.End B V) : Prop :=
  Function.Injective f → ∃ g : U →ₗ[B] V, Function.Injective g

end Langlands.Shimura.PEL.KottwitzPointCount
