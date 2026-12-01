import Langlands.Automorphic.AssociatedUniquenessStatement

/-! # Uniqueness of the Weil side of a weak association from weak-equivalence rigidity -/

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

universe u uV uW uP uQ

/-- Henniart (2000), §2.2: the variant of the Chebotarev density theorem for the relative
Weil group of an arithmetic fundamental class (weakly equivalent continuous semisimple
representations are equivalent) implies that two semisimple representations weakly
associated with one actual cuspidal class are equivalent. -/
def AssociatedRepresentationUniquenessReductionStatement : Prop :=
  WeakEquivalenceRigidityStatement.{u, uV, uW} →
    AssociatedRepresentationUniquenessStatement.{u, uV, uW, uP, uQ}

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
