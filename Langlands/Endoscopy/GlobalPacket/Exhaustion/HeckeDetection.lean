import Langlands.Endoscopy.GlobalPacket.Exhaustion.OrdinaryDetection
import Langlands.Stabilization.Global.HeckePartition

/-! # Exhaustion on the fibres of the joint Hecke spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

universe u v

section

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  (D : HeckeDiscrete X) {Q : Type v} (q : ↥(X.U.CA X.D) → Q)
  (S : Finset (FinitePlace F)) (hS : X.V ⊆ S)

/-- At each good level keep the whole fibre over a radius and an image class. -/
abbrev fibre (p : ℝ × Q) := (D.level S hS).fibre (q ∘ classOf) p.1 p.2

/-- The selected closed subspace belonging to a member of a fibre. -/
abbrev selectedSpace (p : ℝ × Q) (i : fibre D q S hS p) :=
  SelectedTrace.space ((D.level S hS).ordinaryParts D.reductive i.val)

end

/-- Exhaustion from equality with the trace of the genuine global discrete
compression on each fibre. The trace of the smaller blocks is summed only
on allowed positive tests. -/
def HeckeDetectionStatement : Prop :=
  GroupedDetectionStatement.{0,max u v,0} → OrdinaryDetectionStatement.{u,v,0} →
  HeckePartitionStatement.{v} → HeckeDiscreteStatement.{v} → HeckeLevelsStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    (X : HeckeStage F) [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (D : HeckeDiscrete X) {Q : Type v} (q : ↥(X.U.CA X.D) → Q),
    D.CommonNorms → (∀ S h, (D.level S h).Characters D.reductive) →
    (∀ S h, (D.level S h).Full D.reductive) →
    (∀ t c f, IsTraceClass (D.operator q t c f)) →
    ∀ (σ : HeckeData.Symmetries F X.G) {J : Type u}
      (V : J → Finset (FinitePlace F)) (hV : ∀ j, X.V ⊆ V j)
      (f : ∀ j, X.Level (V j)),
    (∀ j, AllowedTest (D.level (V j) (hV j)).twist.smooth X.D σ X.U.K (V j) (f j).val) →
    ApproximatesLocalKernels Measure.haar V (fun j => (f j).val) →
    (∀ j, ∃ T : Lp ℂ 2 (canonicalMeasure F X.G) →L[ℂ] Lp ℂ 2 (canonicalMeasure F X.G),
      canonicalIntegratedAction F X.G D.reductive (f j).val (D.test (includeLevel (f j))) =
        star T * T) →
    ∀ (W : ∀ j p i, Submodule ℂ (selectedSpace D q (V j) (hV j) p i))
      [∀ j p i, CompleteSpace (W j p i)],
    (∀ j (p : ℝ × Q), HasSum (fun i : fibre D q (V j) (hV j) p =>
      operatorTrace (E := W j p i) (orthogonalCompression (W j p i)
        ((D.level (V j) (hV j)).ordinaryOp D.reductive (f j) (D.test (includeLevel (f j))) i.val)))
        (operatorTrace (D.operator q p.1 p.2 (includeLevel (f j))))) →
    discreteSpectrum F X.G D.reductive =
      (⨆ j, ⨆ p, ⨆ i, (W j p i).map
        (selectedSpace D q (V j) (hV j) p i).subtype).topologicalClosure

end Langlands.Endoscopy.GlobalPacket.Exhaustion
