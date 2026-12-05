import Langlands.Automorphic.AssociatedRepresentationUniquenessReductionProof
import Langlands.Automorphic.WeakEquivalenceRigidityProof

/-! # Uniqueness of the Weil side of a weak association with a cuspidal class

Henniart (2000), §2.2: two semisimple representations of the relative Weil group `W_{E/F}`
of an arithmetic fundamental class that are weakly associated with the same actual cuspidal
class of `GL_{r+1}` over `F` are equivalent. -/

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

universe u uV uW uP uQ

/-- Henniart (2000), §2.2, uniqueness of the Weil side for cuspidal classes: the reduction
`associatedRepresentationUniquenessReduction` applied to the weak-equivalence rigidity
`weakEquivalenceRigidity`. -/
theorem associatedRepresentationUniqueness :
    AssociatedRepresentationUniquenessStatement.{u, uV, uW, uP, uQ} :=
  associatedRepresentationUniquenessReduction weakEquivalenceRigidity

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
