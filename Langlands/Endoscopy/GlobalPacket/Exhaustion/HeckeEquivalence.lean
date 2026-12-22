import Langlands.Endoscopy.GlobalPacket.Exhaustion.OrdinaryDetection
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SumEquivalence
import Langlands.Stabilization.Global.HeckeMultiplicity

/-! # Symmetric Hecke comparison on the actual discrete fibre -/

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

universe u v w r

/-- On a fixed radius and class fibre, identify the canonical compression
with a Hilbert sum of occurrences for all symmetric tests. -/
def HeckeEquivalenceStatement : Prop :=
  TraceMatchStatement.{0,max v w} → TraceEquivalenceStatement.{0,max v w} →
  SumEquivalenceStatement.{0,v,w} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)
    {Q : Type r} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
    (σ : HeckeData.Symmetries F X.G) {I : Type v}
    (π : I → TestAction.{w} (HeckeDiscrete.volume X) (X.D.symmetric σ))
    {J : Type u} (V : J → Finset (FinitePlace F)) (k : J → X.D.symmetric σ),
    let R := fun f : X.D.symmetric σ => D.operator q t c ⟨f.val, f.property.1⟩
    ApproximatesLocalKernels Measure.haar V (fun j => (k j).val) →
    (∀ i g x, ‖(π i).π g x‖ = ‖x‖) →
    (∀ f g, ∃ h, R h = R f * R g ∧ ∀ i, (π i).act h = (π i).act f * (π i).act g) →
    (∀ f, ∃ h, R h = star (R f) ∧ ∀ i, (π i).act h = star ((π i).act f)) →
    (∀ f, IsTraceClass (R f) ∧
      HasSum (fun i => operatorTrace ((π i).act f)) (operatorTrace (R f))) →
    ∃ e : SelectedTrace.space (D.parts q t c) ≃ₗᵢ[ℂ] lp (fun i => (π i).V) 2,
      ∀ f x i, e (R f x) i = (π i).act f (e x i)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
