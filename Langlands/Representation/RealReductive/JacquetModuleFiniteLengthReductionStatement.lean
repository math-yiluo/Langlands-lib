import Langlands.Algebra.HarishChandra.HarishChandraIsomorphismStatement
import Langlands.Algebra.HarishChandra.RootReflectionGroupFiniteStatement
import Langlands.Algebra.HarishChandra.SplitCartanOfReductiveStatement
import Langlands.Algebra.HarishChandra.InvariantEvaluationStatement
import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientStatement
import Langlands.Representation.RealReductive.JacquetModuleFiniteLengthStatement

/-! # The finite length of the Jacquet module from its inputs -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Casselman's theorem (`X / 𝔫_ℂ X` is finite-dimensional), the splitness of the Cartan
subalgebras of a reductive complex Lie algebra, the Harish-Chandra isomorphism, the finiteness of
the root reflection group, and the separation of the orbits of a finite group by invariant
polynomials together imply the finite length of the Jacquet module `X^*[𝔫]` of a finitely
generated admissible `(𝔤_ℂ, K)`-module for a minimal parabolic pair, in inner type. -/
def JacquetModuleFiniteLengthReductionStatement : Prop :=
  CasselmanNilradicalQuotientStatement.{u, v, w} →
    Langlands.Algebra.HarishChandra.SplitCartanOfReductiveStatement.{u} →
      Langlands.Algebra.HarishChandra.HarishChandraIsomorphismStatement.{u} →
        Langlands.Algebra.HarishChandra.RootReflectionGroupFiniteStatement.{0, u} →
          Langlands.Algebra.InvariantEvaluationStatement.{0, u, u} →
            JacquetModuleFiniteLengthStatement.{u, v, w}

end Langlands.RealReductive
