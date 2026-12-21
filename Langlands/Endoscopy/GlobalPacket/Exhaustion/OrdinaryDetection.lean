import Langlands.Endoscopy.GlobalPacket.Exhaustion.Tests
import Langlands.Endoscopy.GlobalPacket.Exhaustion.GroupedDetection
import Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

/-! # From grouped ordinary traces to the full discrete subspace -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis.OperatorIdeals Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.TraceFormula
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

universe u v w

/-- The test family comes arbitrarily close in `L¹` to probability kernels
supported in any chosen identity neighbourhood, at arbitrarily large levels. -/
def ApproximatesLocalKernels {A : Type*} [TopologicalSpace A] [One A] [MeasurableSpace A]
    (m : Measure A) {P J : Type*} (V : J → Finset P) (f : J → A → ℂ) : Prop :=
  ∀ (S : Finset P) (U : Set A), IsOpen U → 1 ∈ U → ∀ δ : ℝ, 0 < δ →
    ∃ j, S ⊆ V j ∧ ∃ g : A → ℝ, Integrable g m ∧ (∀ a, 0 ≤ g a) ∧
      (∫ a, g a ∂m) = 1 ∧ Function.support g ⊆ U ∧ (∫ a, ‖f j a - (g a : ℂ)‖ ∂m) < δ

/-- A block includes the whole isotypic part of each selected class. -/
abbrev block {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {d : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (FinitePlace F)) (a : Label F G hsmooth) :=
  SelectedTrace.space (levelSelectedParts hG hsmooth a.ν L V a.c)

/-- Conditional exhaustion on the canonical quotient from cofinal label
coverage, scalar approximation and two grouped sums for ordinary tests. -/
def OrdinaryDetectionStatement : Prop :=
  GroupedDetectionStatement.{0,max u v,w} →
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (D : HeckeData F G) (σ : HeckeData.Symmetries F G)
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    {J : Type u} {d : J → ℕ} (hsmooth : ∀ j, SmoothOfRelativeDimension (d j) G.X.hom)
    (V : J → Finset (FinitePlace F)) (f : J → AdelicGroupPoints F G → ℂ)
    (hf : ∀ j, AllowedTest (hsmooth j) D σ L (V j) (f j))
    {R : J → Type v} {I : ∀ j, R j → Type w}
    (a : ∀ j r, I j r → Label F G (hsmooth j))
    (W : ∀ j r i, Submodule ℂ (block hG L (V j) (a j r i))) [∀ j r i, CompleteSpace (W j r i)]
    (z : ∀ j, R j → ℂ),
    ApproximatesLocalKernels Measure.haar V f →
    (∀ j, ∃ T : Lp ℂ 2 (canonicalMeasure F G) →L[ℂ] Lp ℂ 2 (canonicalMeasure F G),
      canonicalIntegratedAction F G hG (f j) (hf j).integrable = star T * T) →
    (∀ E : isotypicParts (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
      (norm_canonicalL2RightAction hG), ∃ S, ∀ j, S ⊆ V j → ∃ r i,
        E ∈ levelSelectedParts hG (hsmooth j) (a j r i).ν L (V j) (a j r i).c) →
    (∀ j r, HasSum (fun i : I j r => operatorTrace (summandCompression
      (block hG L (V j) (a j r i)) (canonicalIntegratedAction F G hG (f j) (hf j).integrable)))
      (z j r)) →
    (∀ j r, HasSum (fun i : I j r => operatorTrace (E := W j r i)
      (orthogonalCompression (W j r i) (summandCompression (block hG L (V j) (a j r i))
        (canonicalIntegratedAction F G hG (f j) (hf j).integrable)))) (z j r)) →
    discreteSpectrum F G hG =
      (⨆ j, ⨆ r, ⨆ i, (W j r i).map (block hG L (V j) (a j r i)).subtype).topologicalClosure

end Langlands.Endoscopy.GlobalPacket.Exhaustion
