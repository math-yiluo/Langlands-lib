import Langlands.Representation.RealReductive.KFiniteMultiplierProof
import Langlands.Representation.RealReductive.TwistedEulerPoincareFunctionReductionProof
import Langlands.Representation.RealReductive.TwistedEulerPoincarePrincipleProof

namespace Langlands.RealReductive

open Langlands.Shimura
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace

set_option autoImplicit false
universe w w₂

theorem twistedEulerPoincareFunction (n : ℕ) :
    TwistedEulerPoincareFunctionStatement.{w, w₂} n :=
  twistedEulerPoincareFunctionReduction n (fun R => kFiniteMultiplier R)
    (fun R => twistedEulerPoincarePrinciple R)

end Langlands.RealReductive
