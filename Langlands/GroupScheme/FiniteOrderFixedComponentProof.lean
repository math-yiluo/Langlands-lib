import Langlands.GroupScheme.FiniteOrderFixedComponentReduction
import Langlands.GroupScheme.JordanComponentsProof
import Langlands.GroupScheme.FiniteOrderStableTorusProof

/-! # No prime-to-order torsion in the component group of the fixed points: proof -/

universe u

namespace Langlands.GroupScheme

/-- Let `G` be a connected reductive group over a field of characteristic zero and `α` an
automorphism of `G` with `α ^ m = 1`. If `c` is a rational point of the fixed-point group `G^α`
and `c ^ ℓ` lies in the identity component for a prime `ℓ` coprime to `m`, then `c` lies in the
identity component. -/
theorem finiteOrderFixedComponent : FiniteOrderFixedComponentStatement.{u} :=
  finiteOrderFixedComponent_of_jordanComponents_of_stableTorus jordanComponents
    finiteOrderStableTorus

end Langlands.GroupScheme
