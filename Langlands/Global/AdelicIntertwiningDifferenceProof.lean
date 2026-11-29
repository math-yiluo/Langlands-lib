import Langlands.Automorphic.GroupSchemeArithmeticHarishChandraInduction
import Langlands.Automorphic.GroupSchemeHarishChandraParabolicReduction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Global.AdelicConstantTermSplitFinitenessReduction
import Langlands.Global.AdelicEisensteinConstantTermProof
import Langlands.Global.FinitePlaceIwasawaProof
import Langlands.Global.IntertwiningDifference.DifferenceProof

/-! # The difference identity for intertwining operators

Bernstein–Lapid §8.5 uses translation by a regular element of `𝔄_Q` to isolate the intertwining
operator `M(w, λ)φ` in the constant term along `Q`, twisted by `-wλ`, of the Eisenstein series
`E(φ, λ)`. -/

universe u

namespace Langlands.Global

open Langlands.Automorphic.GroupSchemeFunctions

/-- `IntertwiningConstantTermDifferenceStatement` holds: the two annihilating translation
polynomials of the difference-operator argument of Bernstein–Lapid §8.5 exist. -/
theorem intertwiningConstantTermDifference : IntertwiningConstantTermDifferenceStatement.{u} := by
  have hCenter : ParabolicLeviCenterRestrictionStatement.{u} :=
    parabolicLeviCenterRestriction
  have hFiniteness : ParabolicHarishChandraFinitenessStatement.{u} :=
    parabolicHarishChandraFiniteness_of_arithmetic_and_center
      (arithmeticHarishChandraFiniteness_of_leviCenterRestriction hCenter) hCenter
  exact intertwiningConstantTermDifference_of eisensteinConstantTerm
    (constantTermSplitComponentFiniteness_of_parabolicHarishChandraFiniteness hFiniteness)
    FinitePlaceGroupPoints.parabolicIwasawaStatement

end Langlands.Global
