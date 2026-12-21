import Langlands.Stabilization.Spectral.SliceSeparation
import Langlands.Stabilization.Spectral.CanonicalSliceTransfer
import Langlands.Stabilization.Spectral.InducedSlice
import Langlands.Stabilization.Spectral.RestrictedSlice
import Langlands.Stabilization.Spectral.ProperRemainderIdentification

/-! # Separation for the realized proper Levi family and restricted tests -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

universe u w z

/-- The input results for the comparison, with the frequency bounds on individual
families left separate. -/
structure SliceInputs : Prop where
  induced : InducedSliceStatement
  canonical : CanonicalSliceTransferStatement.{u,z}
  separation : SliceSeparationStatement.{u,w,z}
  traceClass : SliceTraceClassStatement.{0,0,u}
  norms : TraceNormBoundsStatement.{0,0,0,0,0}
  regular : RestrictedSliceStatement.{u}
  translate : CharacterTranslateStatement
  level : LevelSelectedTranslateEstimateStatement
  identification : ProperRemainderIdentificationStatement.{u,w}
  weights : ProperCoefficientStatement
  standard : StandardAtZeroStatement

/-- Smooth restricted tensors with the indicated omitted unit factors. -/
def IsRestrictedTensor {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (V : Finset (Langlands.Global.FinitePlace F)) (f : AdelicGroupPoints F G → ℂ) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  ∃ (finf : InfiniteAdelicGroupPoints F G → ℂ)
    (fs : ∀ v : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr v))),
    ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) 𝓘(ℝ, ℂ) ∞ finf ∧
    HasCompactSupport finf ∧ f = restrictedAdelicTest L V finf fs

/-- The coefficient at zero is the selected canonical compression trace plus the
integral of the independently realized MW sum. -/
def ProperSliceSeparationStatement : Prop :=
  SliceInputs.{u,w,z} →
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ) (h : ProperInputs.{w}) (S : Slice B)
    [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))]
    (labels : Set (Label F G D.hsmooth)) (s : labels)
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (_ : IsRestrictedLevel (G := G) L) (V : Finset (Langlands.Global.FinitePlace F))
    {J : Type z} (f : J → AdelicGroupPoints F G → ℂ) (_ : ∀ t, IsRestrictedTensor D.hsmooth L V (f t)),
    let P := R.terms h s.val L V
    let r := canonicalLabel B.ξ B.continuous_ξ s.val
    let mHaar := (Measure.haar : Measure (AdelicGroupPoints F G))
    (∀ t (hf : Integrable (f t) mHaar),
      TraceNormEstimate (fun (j : labels) p => mainOp j.val L V B hf p)) →
    (∀ t (hf : Integrable (f t) mHaar) i,
      TraceNormEstimate (fun (j : labels) p => (piDisc j.val L V B P hf p).proper i)) →
    (B.ξ = 1 → r = s.val) ∧ R.Realizes h P.transferOp ∧
    R.Standard (fun i => (P.intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space)) ∧
    ∃ (hf : ∀ t, Integrable (f t) mHaar)
      (hs : ∀ t, Integrable (fun g => B.splitTest (f t) (g, 0)) S.measure),
      (∀ t, IntegrableTraces s.val L V B P (hf t)) ∧
      ∀ T W, R.Realizes h T → R.Standard W →
        DiscreteTermSeparation (fun t => coefficient s.val L V B P (hf t) 0)
          (fun t => ∫ p, R.mwSum h s.val L V (hf t) p T W)
          (fun t => integratedOperator S.measure (norm_canonicalL2RightAction D.hG)
            (fun x => (continuous_canonicalL2RightAction_orbit D.hG x).aestronglyMeasurable)
            (SelectedFourier.shift B.ξ 1 (fun g => B.splitTest (f t) (g, 0)))
            (SelectedFourier.integrable_shift 1
              (continuous_subtype_val.comp B.continuous_ξ).aestronglyMeasurable (hs t)))
          B.U (levelSelectedParts D.hG D.hsmooth r.ν L V r.c)

end Langlands.Stabilization.Spectral
