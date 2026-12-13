import Langlands.Representation.RealReductive.Bridge.ClozelComplexTestStatement
import Langlands.Representation.RealReductive.TwistedEulerPoincareFunctionStatement
import Langlands.Representation.RealReductive.TwistedEulerPoincareValueStatement

namespace Langlands.RealReductive.Bridge
open Langlands.Shimura.ClozelRealPlace

def ClozelComplexTestReductionStatement : Prop :=
  ∀ n : ℕ, TwistedEulerPoincareFunctionStatement.{0,0} n →
    TwistedEulerPoincareValueStatement.{0,0} n → ClozelComplexTestStatement n

end Langlands.RealReductive.Bridge
