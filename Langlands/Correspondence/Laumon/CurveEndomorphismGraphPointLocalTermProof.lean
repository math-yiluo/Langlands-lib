import Langlands.Correspondence.Laumon.CurveEndomorphismGraphCoincidenceReduction
import Langlands.Correspondence.Laumon.GraphSupportedClassSectionClassProof
import Langlands.Correspondence.Laumon.SectionCoincidenceLocalTermProportionalProof

/-!
# Proportionality of local terms at an isolated fixed point

The coincidence reduction combines the graph supported-class comparison with
the relative coincidence proportionality of sections of a smooth relative
curve.
-/

universe u

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- The `ℚ̄_ℓ` proportionality analogue of SGA 5, Exposé III, (4.12.1): the
local terms of the graph classes of endomorphisms of a curve at an isolated
fixed point are the fixed-point multiplicities times a factor chosen
independently of the endomorphism. The factor is not determined here; SGA 5
works with torsion coefficients and specifies the factor as a fibre pairing. -/
theorem curveEndomorphismGraphPointLocalTermProportional :
    CurveEndomorphismGraphPointLocalTermProportionalStatement.{u} :=
  curveEndomorphismGraphPointLocalTermCoincidenceReduction
    graphSupportedClassSectionClass sectionCoincidenceLocalTermProportional

end Langlands.Henniart.Laumon
