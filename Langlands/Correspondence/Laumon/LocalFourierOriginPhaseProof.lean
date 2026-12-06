import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseReduction
import Langlands.Correspondence.Laumon.TraitSpecializationTriangleProof
import Langlands.Correspondence.Laumon.InfiniteChartLisseVanishingProof
import Langlands.Correspondence.Laumon.CurvePerverseOriginGenericConeProof
import Langlands.Correspondence.Laumon.LocalFourierChartFunctorialComparisonProof

/-!
# The finite-origin phase of the local Fourier transform

`localFourierOriginPhaseFromVanishingCycles` proves
`LocalFourierOriginPhaseFromVanishingCyclesStatement`: Laumon's stationary phase at the finite
origin (Laumon 1987, Proposition (2.3.3.1), printed p. 161) for a curve-perverse input on the
affine line, in the form of Fu 2014, Lemma 4.1. It applies `localFourierOriginPhaseReduction` to
the four theorems proving its premises.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The finite-origin phase of the local Fourier transform** (Laumon 1987, (2.3.3.1); Fu 2014,
Lemma 4.1). For a perverse input on the affine line and a nontrivial additive character, degree
`−1` of the stalk at the origin of the vanishing cycles of the Fourier kernel on the chart at
infinity is equivariantly isomorphic to the local Fourier transform `F^(0,∞')` of the generic
vanishing cycles of the input. -/
theorem localFourierOriginPhaseFromVanishingCycles :
    LocalFourierOriginPhaseFromVanishingCyclesStatement.{u} :=
  localFourierOriginPhaseReduction traitSpecializationTriangleExists infiniteFourierLisseVanishing
    curvePerverseOriginGenericCone localFourierChartFunctorialComparison

end Langlands.Henniart.Laumon
