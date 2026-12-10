import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientStatement
import Langlands.Representation.RealReductive.JacquetModuleExactnessStatement
import Langlands.Representation.RealReductive.JacquetModuleFiniteLengthStatement
import Langlands.Representation.RealReductive.MinimalParabolicPairExistenceStatement
import Langlands.Representation.RealReductive.OsborneFiniteGenerationStatement

/-! # Finite length of finitely generated admissible modules from the Jacquet module -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Wallach's proof of Theorem 4.2.1 (1988, printed p. 112) as an implication: the existence of
a minimal parabolic pair, Casselman's theorem on `X / 𝔫X`, Osborne's finite generation over
`U(𝔫_ℂ)`, the exactness of the Jacquet module
`X ↦ X^*[𝔫]` and the chain conditions on the `𝔤_ℂ`-stable subspaces of `X^*[𝔫]` together give
the finite length of every finitely generated admissible `(𝔤_ℂ, K)`-module in inner type. -/
def FinitelyGeneratedAdmissibleGKFiniteLengthReductionStatement : Prop :=
  MinimalParabolicPairExistenceStatement.{u, v} →
    CasselmanNilradicalQuotientStatement.{u, v, w} →
    OsborneFiniteGenerationStatement.{u, v, w} →
    JacquetModuleExactnessStatement.{u, v, w, w} →
    JacquetModuleFiniteLengthStatement.{u, v, w} →
    FinitelyGeneratedAdmissibleGKFiniteLengthStatement.{u, v, w}

end Langlands.RealReductive
