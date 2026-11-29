import Langlands.BaseChange.SigmaDiscreteRegularDescentReduction
import Langlands.BaseChange.SigmaDiscreteRegularDescentReductionStatement

/-! # Proof of the reduction of the regular σ-descent to two global statements and a local criterion

This module proves `SigmaDiscreteRegularDescentReductionStatement` at all of its universe
parameters, as an application of `sigmaDiscreteRegularDescentStatement_of_globalization`. See the
paired Markdown.
-/

universe u v uV uW

namespace Langlands.BaseChange

/-- **Reduction of the regular σ-descent.** The twisted globalization of σ-discrete series and
the descent with a trace identity of σ-stable cusps (two global statements), together with the
square-integrability of a generic unitarizable regular σ-descent (a local criterion), imply
`SigmaDiscreteRegularDescentStatement`. -/
theorem sigmaDiscreteRegularDescentReduction :
    SigmaDiscreteRegularDescentReductionStatement.{u, v, uV, uW} :=
  fun hD2 hD3 hSq => sigmaDiscreteRegularDescentStatement_of_globalization hD2 hD3 hSq

end Langlands.BaseChange
