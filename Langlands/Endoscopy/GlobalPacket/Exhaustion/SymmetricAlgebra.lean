import Langlands.Endoscopy.GlobalPacket.Exhaustion.SymmetricKernels
import Langlands.Endoscopy.GlobalPacket.Exhaustion.HeckeEquivalence
import Langlands.Stabilization.Spectral.AdelicHeckeTest
import Langlands.Analysis.ConvolutionIntegral

/-! # The same Hecke products and adjoints on the discrete fibre and packet actions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Spectral
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

universe v w r

/-- Common convolution and conjugate-inversion witnesses for the canonical action,
its discrete compression, and an arbitrary family of unitary integrated test actions. -/
def SymmetricAlgebraStatement : Prop :=
  HeckeLevelsStatement → HeckeKernelsStatement → SymmetricKernelsStatement →
  AdelicHeckeTestStatement →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)
    {Q : Type r} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
    (σ : HeckeData.Symmetries F X.G), HeckeData.Covers X.U.K → LocalInvolutions X.D σ X.U.K →
  ∀ {I : Type v} (π : I → TestAction.{w} (HeckeDiscrete.volume X) (X.D.symmetric σ)),
    (∀ i g x, ‖(π i).π g x‖ = ‖x‖) →
    let R := fun f : X.D.symmetric σ => canonicalIntegratedAction F X.G D.reductive f.val
      (D.test ⟨f.val, f.property.1⟩)
    let M := fun f : X.D.symmetric σ => D.operator q t c ⟨f.val, f.property.1⟩
    (∀ f g : X.D.symmetric σ, ∃ h : X.D.symmetric σ,
      h.val = Langlands.Hecke.convolutionIntegral Measure.haar f.val g.val ∧
      R h = R f * R g ∧ M h = M f * M g ∧ ∀ i, (π i).act h = (π i).act f * (π i).act g) ∧
    (∀ f : X.D.symmetric σ, ∃ h : X.D.symmetric σ, h.val = (fun x => conj (f.val x⁻¹)) ∧
      R h = star (R f) ∧ M h = star (M f) ∧ ∀ i, (π i).act h = star ((π i).act f))

end Langlands.Endoscopy.GlobalPacket.Exhaustion
