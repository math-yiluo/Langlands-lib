import Langlands.Automorphic.AssociatedGammaTCReductionProof
import Langlands.Global.Factors.CuspidalPairGlobalFunctionalEquationTCProof

/-!
# Henniart's Théorème 2.3 over totally complex fields

A proof of `AssociatedGammaTCStatement`: Henniart (2000), Théorème 2.3, for totally complex
base fields. At every finite place, the pair gamma factors of two cuspidal representations
equal those of the weakly associated representations of the relative Weil group.

The proof applies the published reduction `associatedGammaReductionTC` to the published
completed global Rankin–Selberg functional equation over totally complex fields,
`cuspidalPairGlobalFunctionalEquationTC`.
-/

universe u uV uP uQ uE

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open Langlands.Global

/-- **Henniart (2000), Théorème 2.3, over totally complex fields.** The completed global
functional equation of cuspidal pairs over totally complex fields,
`cuspidalPairGlobalFunctionalEquationTC`, is the premise of the reduction
`associatedGammaReductionTC`. -/
theorem associatedGammaTC : AssociatedGammaTCStatement.{u, uV, uP, uQ, uE} :=
  associatedGammaReductionTC cuspidalPairGlobalFunctionalEquationTC

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
