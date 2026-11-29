import Langlands.Automorphic.GroupSchemeArithmeticHarishChandraInduction
import Langlands.Automorphic.GroupSchemeEnvelopingCenterConjugationProof
import Langlands.Automorphic.GroupSchemeHarishChandraParabolicReduction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Global.AdelicInducedConvolutionCenter
import Langlands.Global.AdelicNormalizedConvolutionImaginarySpanReduction

/-! # Finite square-integrable span of normalized convolutions on the imaginary axis

Finite restriction to Levi centers supplies the common center annihilator
and the Harish-Chandra finiteness bound used in the span reduction. -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  InfiniteAdelicGroupPoints

/-- The finite Levi restriction of the ambient center at the identity translate supplies the
Levi comparison needed for one center ideal of the integrated induced action. -/
private theorem inducedConvolutionUniformCenterIdeal_of_leviRestriction
    (hRestr : ParabolicLeviCenterRestrictionStatement.{0}) :
    InducedConvolutionUniformCenterIdealStatement := by
  refine inducedConvolutionUniformCenterReduction adelicEnvelopingCenterConjugation ?_
  intro F _ _ G P M U _ _ p iU l hG hp hU hl hiso d e hsG hsM hcG hcM
  obtain ⟨c, -, hc⟩ := hRestr F G P M U p iU l hG hp hU hl hiso hsG hsM hcG hcM 1
  refine ⟨infiniteLeviRestriction (q := p) l 1, c, fun f m => ?_, hc⟩
  change f.val (_ * 1) = _
  rw [mul_one]

/-- The actual normalized convolutions at imaginary parameters lie in the span of a
fixed finite family of square-integrable inducing forms. -/
theorem normalizedConvolutionImaginarySpan : NormalizedConvolutionImaginarySpanStatement := by
  have hCenter := parabolicLeviCenterRestriction.{0}
  have hArithmetic := arithmeticHarishChandraFiniteness_of_leviCenterRestriction.{0} hCenter
  exact normalizedConvolutionImaginarySpanReduction
    (inducedConvolutionUniformCenterIdeal_of_leviRestriction hCenter)
    (parabolicHarishChandraFiniteness_of_arithmetic_and_center hArithmetic hCenter)

end Langlands.Global
