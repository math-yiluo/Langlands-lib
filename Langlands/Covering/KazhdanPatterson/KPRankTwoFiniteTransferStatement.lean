import Langlands.Covering.KazhdanPatterson.KPLinearOrbitalWeight
import Langlands.Covering.KazhdanPatterson.KPTraceCoverData

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory HarmonicAnalysis Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Rank-two matches at the displayed places, with Haar ratios chosen before
all test functions and a single product formula in both parities. -/
def KPRankTwoFiniteTransferStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  let Fv := fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion
  letI : ∀ p, MeasurableSpace (GeneralLinear 2 (Fv p)) := fun _ => borel _
  ∀ (e : ∀ p, FiniteCompletion K p ≃+* Fv p) (he : ∀ p, Continuous (e p) ∧ Continuous (e p).symm)
    (V : Finset (Global.FinitePlace K)),
    (∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n) →
  let T := fun p : V => kpFinitePlaceTwistedCocycle hζ p.val 0 C.hc C.ρ
  let B := fun p : V => (T p).Extension
  ∀ D : ∀ p, LocalSplitData (projection (T p)),
    letI : ∀ p, TopologicalSpace (B p) := fun p => (D p).topology
    letI : ∀ p, MeasurableSpace (B p) := fun _ => borel _
    ∀ (μ : ∀ p, Measure (B p)) [∀ p, (μ p).IsHaarMeasure],
    ∃ s : V → ℝ≥0,
      ((kpInfinitePowerScale K 2 n : ℂ) *
        ∏ p : V, kpMatchedTraceScale (Fv p.val) 2 n 0 (s p) = ∏ p : V, (s p : ℂ)) ∧
      ∀ p : V, 0 < s p ∧ (μ p).map (projection (T p)) = s p • kpLinearCompletionHaar e he 1 p.val ∧
      ∀ ft : SchwartzBruhat (B p), (∀ a x, ft (inl (T p) a * x) =
        ((kpFinitePlaceCoefficientCharacter hζ p.val C.ε.val C.ε.property).val a : ℂ)⁻¹ * ft x) →
      (∃ f : SchwartzBruhat (GeneralLinear 2 (Fv p.val)),
        KPLinearOrbitalMatch (r := 1) (D p) f ft) ∧
      ∀ f : SchwartzBruhat (GeneralLinear 2 (Fv p.val)), KPLinearOrbitalMatch (r := 1) (D p) f ft →
        KPLinearTraceTransfer (r := 1) e he (D p) C.ε.val C.ε.property (μ p) ft
          (kpMatchedTraceScale (Fv p.val) 2 n 0 (s p) • f)

end Langlands.KazhdanPatterson
