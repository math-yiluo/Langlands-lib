import Langlands.Automorphic.AssociatedCuspidalFactorReduction
import Langlands.Automorphic.AssociatedTemperedFactorProof
import Langlands.Automorphic.AssociatedSupercuspidalInductionProof

/-!
# Proof of Henniart's Corollaire 2.4

A proof of
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedCuspidalFactorStatement`
(Henniart 2000, Corollaire 2.4) at all five universe levels. By Théorème 2.4 each
automorphic local factor is equivalent to a normalized product induction of unitarizable
supercuspidal representations and is therefore tempered. Restricting the unitary Weil
representations along the local map gives unitary local components. Corollaire 2.3 then
gives the L, dual L and epsilon equalities. The proof uses the reduction
`associatedCuspidalFactor_of_supercuspidalInduction_of_tempered`, applied to the proofs of
its two premises.
-/

noncomputable section

set_option autoImplicit false

universe u uV uP uQ uE

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

/-- **Henniart (2000), Corollaire 2.4.** For irreducible unitary relative Weil
representations `S`, `S'` weakly associated with actual cuspidal classes of unitary central
character, at every finite place where the two automorphic local factors are irreducible
and admissible, the pair L-factors, the dual pair L-factors and the pair epsilon factors
of the two sides agree. -/
theorem associatedCuspidalFactor :
    AssociatedCuspidalFactorStatement.{u, uV, uP, uQ, uE} :=
  associatedCuspidalFactor_of_supercuspidalInduction_of_tempered
    associatedSupercuspidalInduction.{u, uV, uP, uQ}
    associatedTemperedFactor.{u, uV, uP, uQ, uE}

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
