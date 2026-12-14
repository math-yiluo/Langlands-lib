import Langlands.Representation.RealReductive.DiscreteSeriesCartanMomentRecognition
import Langlands.Representation.RealReductive.CompactCentreDerivedProductProof
import Langlands.Representation.RealReductive.FullSliceFundamentalSeries
import Langlands.Representation.RealReductive.CompactCartanFundamentalSeriesProof
import Langlands.Representation.RealReductive.BlattnerCartanTraceProof
import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidality
import Langlands.Representation.RealReductive.CuspidalRegularMomentReductionProof
import Langlands.Representation.RealReductive.CompactCartanOrbitalSmoothExtensionProof
import Langlands.Representation.RealReductive.CompactCartanOrbitalEvaluation
import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityProof

/-! # The alternating Weyl expansion for disconnected `⁰G` -/

namespace Langlands.RealReductive

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The discrete series and their nondegenerate limits have a single Weyl alternant
on the elliptic Cartan ρ-cover when the norm-one group is disconnected. -/
theorem discreteSeriesCartanExpansionDisconnected
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) :
    DiscreteSeriesCartanExpansionDisconnectedStatement.{u,v,w} R := by
  apply DiscreteSeriesCartanExpansionStatement.disconnected
  apply discreteSeriesCartanExpansion_of_cartanMoments R (fun _ => compactCentreDerivedProduct _)
  intro D _ _ _ S hc _ _ 𝔱 h𝔱 m b ν hν
  refine ⟨?_, discreteCoefficientCuspidality S, ?_, discreteEllipticOrthogonality S⟩
  · intro lam hl hr
    have hm := b.measurable_eq
    subst m
    exact S.fullSliceRegularParameterExistence_of_fundamentalSeries compactCartanFundamentalSeries
      (blattnerCartanTrace S) hc (S.zeroGroup_eq_top_of_isCompactCartan h𝔱)
      ν hν 𝔱 lam h𝔱 hl hr
  · exact cuspidalRegularMomentReduction S
      (cuspidalIdentityLimit_of_orbitalEvaluation (fun _ _ hn => (hn ⟨𝔱, h𝔱⟩).elim)
        (compactCartanOrbitalSmoothExtension S) (compactCartanOrbitalEvaluation S))

end Langlands.RealReductive
