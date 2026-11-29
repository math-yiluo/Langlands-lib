import Langlands.Automorphic.GroupSchemeEnvelopingCenterConjugationProof
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Global.AdelicInducedConvolutionCenter

/-! # A uniform centre ideal for the integrated induced action

The reduction `inducedConvolutionUniformCenterReduction` is applied to the adjoint invariance
of the ambient enveloping centre and to the parabolic Levi centre comparison at the identity
translate. -/

open scoped CategoryTheory.MonObj

namespace Langlands.Global

open Langlands.Automorphic.GroupSchemeFunctions

/-- For a smooth, left radical-invariant, centre-finite input and a compactly supported
continuous kernel, one cofinite ideal of the ambient enveloping centre annihilates every
plot-smooth infinite slice of the integrated induced action, for every complex parameter. -/
theorem inducedConvolutionUniformCenterIdeal : InducedConvolutionUniformCenterIdealStatement := by
  apply inducedConvolutionUniformCenterReduction adelicEnvelopingCenterConjugation
  intro F _ _ G P M U _ _ p iU l hG hp hU hl hIso d e hsmoothG hsmoothM hcalcG hcalcM
  obtain ⟨center, _, hCenter⟩ :=
    parabolicLeviCenterRestriction F G P M U p iU l hG hp hU hl hIso
      hsmoothG hsmoothM hcalcG hcalcM 1
  refine ⟨infiniteLeviRestriction (q := p) l 1, center, ?_, hCenter⟩
  intro f m
  change f.val (_ * 1) = _
  rw [mul_one]

end Langlands.Global
