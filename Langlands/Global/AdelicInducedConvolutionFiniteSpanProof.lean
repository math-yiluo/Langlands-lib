import Langlands.Automorphic.GroupSchemeArithmeticHarishChandraInduction
import Langlands.Automorphic.GroupSchemeEnvelopingCenterConjugationProof
import Langlands.Automorphic.GroupSchemeHarishChandraParabolicReduction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Global.AdelicInducedConvolutionCenter

/-! # Finite span of the integrated induced action on square-integrable inducing forms -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

/-- The integrated induced action on `A^2_P` has finite span with entire coefficients. -/
theorem inducedConvolutionFiniteSpan : InducedConvolutionFiniteSpanStatement := by
  have hLevi := parabolicLeviCenterRestriction.{0}
  have hArithmetic := arithmeticHarishChandraFiniteness_of_leviCenterRestriction hLevi
  have hFiniteness := parabolicHarishChandraFiniteness_of_arithmetic_and_center hArithmetic hLevi
  refine inducedConvolutionFiniteSpanReduction
    (inducedConvolutionUniformCenterReduction adelicEnvelopingCenterConjugation ?_) hFiniteness
  intro F _ _ G P M U _ _ p iU l hG hp hU hl hiso d e hsmooth hM hcalc hcM
  obtain ⟨c, _, hc⟩ := hLevi F G P M U p iU l hG hp hU hl hiso hsmooth hM hcalc hcM 1
  refine ⟨infiniteLeviRestriction (q := p) l 1, c, ?_, hc⟩
  intro f m
  change f.val (M.affinePointsTarget (l ≫ p) (CommAlgCat.of F (InfiniteAdeleRing F)) m * 1) = _
  rw [mul_one]

end Langlands.Global
