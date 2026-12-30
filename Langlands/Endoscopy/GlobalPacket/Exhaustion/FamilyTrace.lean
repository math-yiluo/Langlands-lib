import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceAssembly
import Langlands.Stabilization.Global.HeckeParameterForms

/-! # The weighted sum over simple sites and selected packet copies -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Analysis.OperatorIdeals
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL Langlands.Endoscopy.Data
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe k v p r g d w

namespace FamilyTrace
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] {C : CuspidalData.{k}} {n : ℕ} {X : HeckeStage F}
    {Φ : HeckeParameter X E C n} {Idx : Type} {W : Type} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {B : HeckeSystem X Idx}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily Φ C' L a)

/-- A term includes the endoscopic coefficient of its simple site and
one occurrence of each selected copy. -/
def term (O : ∀ j : J.simple, LinearParameters C n →
    OccurrenceModel.{v,p,r,g,d,w} (J.stage j).X (J.stage j).σ)
    (ψ : LinearParameters C n) (Y : J.system.Fam) (i : Σ j, (O j ψ).Index) : ℂ :=
  B.iota i.1.val * operatorTrace (((O i.1 ψ).rep i.2).act (Y.val i.1.val))

end FamilyTrace

/-- On a compatible family the weighted sum over sites and copies
converges unconditionally, with the same correction as for the original
compression traces. -/
def FamilyTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] {C : CuspidalData.{k}} {n : ℕ} {X : HeckeStage F}
    {Φ : HeckeParameter X E C n} {Idx : Type} {W : Type} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {B : HeckeSystem X Idx}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily Φ C' L a)
    (ψ : LinearParameters C n) (ht : J.Traceable (Φ.t ψ) (Φ.c ψ))
    (A : ℝ → X.U.ClassParts X.D) (O : ∀ j : J.simple, LinearParameters C n →
      OccurrenceModel.{v,p,r,g,d,w} (J.stage j).X (J.stage j).σ),
    J.Balance ψ ht A → (∀ j, Assembled (J.stage j) (O j)) →
    ∀ (f : X.D.space) (Y : J.system.Fam), J.system.Matches f Y.val →
      HasSum (FamilyTrace.term J O ψ Y) (Φ.form id A ψ f - J.corrections ψ ht Y)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
