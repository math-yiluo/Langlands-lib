import Langlands.Stabilization.Spectral.CharacterTranslate
import Langlands.TraceFormula.TwistedDiscrete.NormalizedSliceTrace
import Langlands.Global.AdelicLocalFinitenessStatement

/-! # Analytic properties of restricted tests on fixed height slices -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

universe u

/-- Uniform integrality at almost all finite places and the restricted product condition. -/
def IsRestrictedLevel {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v))) : Prop :=
  (∀ v, IsCompact (L v : Set (PlaceGroupPoints F G (.inr v)))) ∧
  IsUniformlyIntegral F G (fun i => match i with
    | .inl _ => ⊥
    | .inr v => (L v).toSubgroup) ∧
  ∀ g : AdelicGroupPoints F G, ∀ᶠ v : Langlands.Global.FinitePlace F in cofinite,
    atPlace F G (.inr v) g ∈ L v

/-- Restricted tests have the regularity needed for Fourier inversion and satisfy
    the translate estimate on the selected subspace for the normalized action. -/
def RestrictedSliceStatement : Prop :=
  CharacterTranslateStatement → LevelSelectedTranslateEstimateStatement →
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    {hsmooth : SmoothOfRelativeDimension d G.X.hom} {hG : IsConnectedReductive G}
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {B : Datum hG A} (S : Slice B)
    (s : Label F G hsmooth)
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (_ : IsRestrictedLevel (G := G) L) (V : Finset (Langlands.Global.FinitePlace F))
    (finf : InfiniteAdelicGroupPoints F G → ℂ)
    (fs : ∀ v : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr v))),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
    ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) 𝓘(ℝ, ℂ) ∞ finf →
    HasCompactSupport finf →
    let f := restrictedAdelicTest L V finf fs
    let mHaar := (Measure.haar : Measure (AdelicGroupPoints F G))
    IsCompact (CanonicalSelectedTrace.outside (G := G) L V : Set (AdelicGroupPoints F G)) ∧
    IsAdelicTestFunction F G f ∧ Integrable f mHaar ∧ S.FourierRegular f ∧
    Integrable (fun g => B.splitTest f (g, 0)) S.measure ∧
    SelectedTrace.HasTranslateEstimate B.action mHaar (mainSpace s L V B) f

end Langlands.Stabilization.Spectral
