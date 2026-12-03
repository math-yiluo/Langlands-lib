import Langlands.BaseChange.RegularSigmaLiftSquareIntegrableReduction
import Langlands.BaseChange.SigmaDiscreteEllipticNonvanishing

/-!
# Square-integrability of a generic unitarizable regular σ-descent

The σ-elliptic nonvanishing of twisted traces of σ-discrete series supplies the hypothesis
of `regularSigmaLiftSquareIntegrableFromEllipticNonvanishing`. See the paired Markdown.
-/

namespace Langlands.BaseChange

/-- A generic unitarizable regular σ-descent of a σ-discrete series is square-integrable
modulo the center. -/
theorem regularSigmaLiftSquareIntegrable.{u, v, uV, uW} :
    RegularSigmaLiftSquareIntegrableStatement.{u, v, uV, uW} :=
  regularSigmaLiftSquareIntegrableFromEllipticNonvanishing sigmaDiscreteEllipticNonvanishing

end Langlands.BaseChange
