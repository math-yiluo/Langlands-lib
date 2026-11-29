import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionNaturality
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionLevels
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionRealization
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionTargetDynamic

/-! # Actual Weyl comparison of smooth intrinsic semistandard sections -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylOrbits WeylComparison ActualConjugateLeviCoherence

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {p q : SemistandardSpectralIndex i}
  (m : LeviModel p) (m' : LeviModel q) (d : CompactData p) (d' : CompactData q)
  (hP : torusCentralizer i ≤ p.levi)
  (n : CompactLift (p := p) (q := q) hP d.compact)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  {hG : IsConnectedReductive G}
  (r : CocharacterPresentation hG p) (r' : CocharacterPresentation hG q)
  (hK : d'.compact = d.compact)
  (D : LeviNormalization r.hom (dynamicInducing r π.obj))

/-- A realizing smooth section equivalence supplies the remaining ingredient
for the closed comparison. -/
theorem closedSectionComparison_of_exists_realizes
    (exists_realizes : ∀ T : ComparisonFamily m d hP n π,
      IsActualFamily m d d' hP n π r r' hK D T → InducingNaturality m d hP n π T →
      ∃ L, Realizes m m' d d' hP n π T L) :
    ClosedSectionComparisonStatement m m' d d' hP n π r r' hK D := by
  intro h
  obtain ⟨T, hT⟩ := exists_actualFamily m d d' hP n π r r' hK D h
  have hN := actualFamily_natural m d d' hP n π r r' hK D T hT
  obtain ⟨L, hL⟩ := exists_realizes T hT hN
  refine ⟨⟨T, hT, hN, L, hL, ?_⟩, actualFamily_eq m d d' hP n π r r' hK D⟩
  exact respectsLevels_of_realizes m m' d d' hP n π r r' hK D T hT L hL

/-- The actual Weyl comparison of smooth intrinsic semistandard orbit sections:
for an intrinsic source normalization, the normalized actual continuation gives a
certified family that is natural under change of inducing representative, is
realized by a smooth section equivalence respecting the prescribed compact
levels, and is unique among such families. -/
theorem closedSectionComparison :
    ClosedSectionComparisonStatement m m' d d' hP n π r r' hK D := by
  intro h
  obtain ⟨U⟩ := nonempty_baseActualComparison d d' hP n π r r' hK D h
  exact closedSectionComparison_of_exists_realizes m m' d d' hP n π r r' hK D
    (fun T hT hN => exists_realizes_of_targetChart m m' d d' hP n π r r' hK D U
      (targetChartEquiv m m' d d' hP n π r r' hK) T hT hN
      (targetCompactAt_comparison m m' d d' hP n π r r' hK)) h

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
