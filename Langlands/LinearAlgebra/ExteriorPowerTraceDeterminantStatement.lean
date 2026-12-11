import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Alternating traces of exterior powers

For an endomorphism `A` of a finite free module `M` of rank `d` over a commutative ring `R`,
the alternating sum of the traces of the exterior powers of `A` is the determinant of
`1 - A`:
`∑_{i=0}^{d} (-1)^i tr(Λ^i A) = det(1 - A)`.
This file states the identity; see `ExteriorPowerTraceDeterminantStatement.md`.
-/

namespace Langlands.LinearAlgebra

universe u v

/-- **Alternating traces of exterior powers.** For a commutative ring `R`, a finite free
`R`-module `M` of rank `d = finrank R M` and an endomorphism `A` of `M`,
`∑_{i=0}^{d} (-1)^i tr(Λ^i A) = det(1 - A)`, where `Λ^i A = exteriorPower.map i A` is the
endomorphism of `⋀[R]^i M` induced by `A`. -/
def ExteriorPowerTraceDeterminantStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] (A : Module.End R M),
    ∑ i ∈ Finset.range (Module.finrank R M + 1),
        (-1 : R) ^ i * LinearMap.trace R (⋀[R]^i M) (exteriorPower.map i A) =
      LinearMap.det (1 - A)

end Langlands.LinearAlgebra
