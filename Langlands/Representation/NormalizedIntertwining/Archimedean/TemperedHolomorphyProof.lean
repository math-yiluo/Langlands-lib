import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPrincipalSeriesBanachExtension
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealTemperedBoundary
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedBoundaryReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictNonvanishingAssembly

/-!
# Tempered holomorphy and nonvanishing over ℝ and ℂ

Mœglin–Waldspurger (1989), §I.1 (2). The length-additive reduction combines closed-cone
holomorphy, strict-cone nonvanishing, and injectivity at zero real inversion differences.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- For real or complex irreducible admissible tempered blocks, the normalized operator
is holomorphic and nonzero on the closed inversion cone. -/
theorem temperedHolomorphy : TemperedHolomorphyStatement :=
  ⟨temperedHolomorphyFor_of_lengthAdditive_of_strict_and_equal
      realTemperedLengthAdditiveValueComposition realTemperedClosedConeHolomorphy
      realTemperedStrictNonvanishing realTemperedInjectivityOnEqualInversions,
    temperedHolomorphyFor_of_lengthAdditive_of_strict_and_equal
      complexTemperedLengthAdditiveValueComposition
      (complexTemperedClosedConeHolomorphy_of_banachExtension complexPrincipalSeriesBanachExtension)
      complexTemperedStrictNonvanishing
      (complexTemperedInjectivityOnEqualInversions_of_banachExtension complexPrincipalSeriesBanachExtension)⟩

end Langlands.NormalizedIntertwining.Archimedean
