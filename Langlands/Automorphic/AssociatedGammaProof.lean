import Langlands.Automorphic.AssociatedGammaFinal
import Langlands.Automorphic.StableTwistGammaMatchProof
import Langlands.Global.Factors.CuspidalPairPoleFactorizationReduction
import Langlands.Global.RankinSelberg.ArchimedeanFactorizationProof

/-!
# Henniart's Théorème 2.3 for weakly associated cuspidal pairs

A proof of `AssociatedGammaStatement`: Henniart (2000), Théorème 2.3. At every finite place,
the pair gamma factors of two cuspidal representations of general linear groups over a number
field equal those of the weakly associated representations of the relative Weil group.

The proof applies the reduction `associatedGamma_of_inputs` to two proved Library theorems:
the completed global Rankin–Selberg functional equation of cuspidal pairs, obtained from
`Langlands.Global.cuspidalPairFunctionalEquationFactorization` and
`Langlands.Global.RankinSelbergGlobal.archimedeanFactorization`, and the stable local
comparison `stableTwistPairGammaMatchStatement`. See the paired Markdown.
-/

universe u uV uP uQ uE

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open Langlands.Global

/-- **Henniart (2000), Théorème 2.3.** The completed global Rankin–Selberg functional equation
of cuspidal pairs, `cuspidalPairFunctionalEquationFactorization` applied to
`RankinSelbergGlobal.archimedeanFactorization`, and the stable local comparison
`stableTwistPairGammaMatchStatement` are the two premises of the reduction
`associatedGamma_of_inputs`. -/
theorem associatedGamma : AssociatedGammaStatement.{u, uV, uP, uQ, uE} :=
  associatedGamma_of_inputs
    (cuspidalPairFunctionalEquationFactorization RankinSelbergGlobal.archimedeanFactorization)
    stableTwistPairGammaMatchStatement

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
