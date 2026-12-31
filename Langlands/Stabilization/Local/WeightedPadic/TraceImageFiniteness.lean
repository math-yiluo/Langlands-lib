import Langlands.Stabilization.Local.WeightedPadic.TraceImageDescent
import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationInputs

/-! # From primitive pairs to the visible elliptic quotient -/

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage

universe u

/-- Level finiteness for primitive pairs suffices for both the span modulo
proper induction and the common central periods. -/
def EllipticReductionStatement : Prop :=
  Generation.PrimitiveFiniteness.{u} → EllipticFinitenessStatement.{u}

#check EllipticReductionStatement

end Langlands.Stabilization.Local.WeightedPadic.TraceImage
