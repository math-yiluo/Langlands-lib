import Langlands.TraceFormula.TwistedDiscrete.SelectionTranslateEstimateStatement
import Langlands.TraceFormula.TwistedDiscrete.SelectionCharacterShift
import Langlands.TraceFormula.TwistedDiscrete.SelectedFourier

/-! # Translate estimates after normalizing the split central character -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

/-- Transfer from the canonical estimate to the selection on the normalized action,
with arbitrary infinitesimal character and away data on that action. -/
def CharacterTranslateStatement : Prop :=
  LevelSelectedTranslateEstimateStatement →
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) (d : ℕ)
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (χ : AdelicGroupPoints F G →* Circle) (_ : Continuous χ)
    (_ : ∀ x ∈ normOneSubgroup F G, χ x = 1)
    (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace F)) (c : AdelicGroupPoints F G → ℂ)
    (_ : ∀ p, IsCompact (L p : Set (PlaceGroupPoints F G (.inr p))))
    (_ : IsCompact (CanonicalSelectedTrace.outside (G := G) L V : Set (AdelicGroupPoints F G)))
    (finf : InfiniteAdelicGroupPoints F G → ℂ)
    (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p))),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) 𝓘(ℝ, ℂ) ∞ finf →
    HasCompactSupport finf →
    Integrable (restrictedAdelicTest L V finf fs) (Measure.haar : Measure (AdelicGroupPoints F G)) →
    SelectedTrace.HasTranslateEstimate
      (characterTwist (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) χ)
      (Measure.haar : Measure (AdelicGroupPoints F G))
      (selectedSubspace 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
        (characterTwist (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) χ)
        (norm_characterTwist (norm_canonicalL2RightAction hG) χ)
        (ofInfinite F G).toMonoidHom ν (CanonicalSelectedTrace.outside (G := G) L V)
        (awayPoints F G V) c)
      (restrictedAdelicTest L V finf fs)

end Langlands.Stabilization.Spectral
