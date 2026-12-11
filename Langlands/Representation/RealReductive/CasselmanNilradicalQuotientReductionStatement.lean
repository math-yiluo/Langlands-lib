import Langlands.Representation.RealReductive.OsborneFiniteGenerationStatement
import Langlands.Representation.RealReductive.AlgebraicSubquotientTheoremStatement
import Langlands.Representation.RealReductive.SubquotientGlobalizationStatement
import Langlands.Representation.RealReductive.ChamberExpansionVanishingStatement
import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientStatement

/-! # Reduction of the nilradical quotient theorem to its analytic inputs -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Osborne's finite generation over `U(𝔫_ℂ)`, the algebraic subquotient theorem, Hilbert
globalization of subquotients, vanishing of chamber expansions with exponents bounded
above, and the asymptotic expansion of matrix coefficients together imply that for a
nonzero finitely generated admissible `(𝔤_ℂ, K)`-module `X` and the nilradical `𝔫` of a
minimal parabolic pair, in inner type, `X ⧸ 𝔫_ℂ X` is finite-dimensional and nonzero. -/
def CasselmanNilradicalQuotientReductionStatement : Prop :=
  OsborneFiniteGenerationStatement.{u, v, w} →
  AlgebraicSubquotientTheoremStatement.{u, v, w, w} →
  SubquotientGlobalizationStatement.{u, v, max v w, max v w, w} →
  ChamberExpansionVanishingStatement.{u, v, 0} →
  CoefficientAsymptoticsStatement.{u, v} →
  CasselmanNilradicalQuotientStatement.{u, v, w}

end Langlands.RealReductive
