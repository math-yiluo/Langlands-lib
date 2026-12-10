import Langlands.Algebra.HarishChandra.HarishChandraIsomorphismStatement
import Langlands.Algebra.HarishChandra.InvariantEvaluationStatement
import Langlands.Algebra.HarishChandra.RootReflectionGroupFiniteStatement
import Langlands.Algebra.HarishChandra.SplitCartanOfReductiveStatement
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonStatement
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraStatement

/-! # Reduction of the infinitesimal character of normalized induction -/

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive

open Langlands.Algebra Langlands.Algebra.HarishChandra

/-- The infinitesimal character, Weyl orbit and exponent bounds for normalized
induction follow from the zero-Levi and smooth comparisons, split Cartans,
finiteness of the root reflection group, the Harish-Chandra isomorphism,
and separation of finite orbits by invariant evaluations. -/
def InducedInfinitesimalCharacterReductionStatement : Prop :=
  ZeroLeviLieAlgebraStatement.{u, v} →
  NormalizedInductionSmoothComparisonStatement.{u, v, w} →
  SplitCartanOfReductiveStatement.{u} →
  RootReflectionGroupFiniteStatement.{0, u} →
  HarishChandraIsomorphismStatement.{u} →
  InvariantEvaluationStatement.{0, u, u} →
  InducedInfinitesimalCharacterStatement.{u, v, w}

end Langlands.RealReductive
