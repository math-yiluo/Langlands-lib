import Langlands.Endoscopy.Classification.StableHeckeSquares
import Langlands.Stabilization.Global.HeckeConnected
import Langlands.Stabilization.Global.HeckeBlockSources
import Langlands.Stabilization.Global.HeckeFrobeniusBlocks

/-! # The ordinary spectral model before specialization to the packet tests -/

noncomputable section
set_option maxRecDepth 5500
set_option maxHeartbeats 3200000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
namespace Langlands.Endoscopy.Classification
universe d b p q z

namespace Late

/-- A quasisplit site of the ordinary recursion, a discrete model reading its
invariant distribution, and the general linear block data for proper terms.
The support and exhaustion hypotheses are restricted to lower degrees. -/
structure OrdinaryOrigin (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (N : ℕ) where
  Idx : Type b
  diagram : Diagram.{p,b} F Idx
  D : HeckeDiagram diagram
  inputs : D.Inputs
  site : Idx
  quasi : (diagram.site site).S.G.toMultipleGroup.IsQuasiSplit
  principal : D.Principal site
  [affine : IsAffineHom (D.X site).G.X.hom]
  [finiteType : LocallyOfFiniteType (D.X site).G.X.hom]
  ordinary : (D.X site).OrdinaryInputs
  model : ordinary.Model.{q,z}
  reads : model.Reads (D.C site)
  A : CuspidalData.{d}
  Z : HeckeStage F
  P : HeckeParameter Z E A N
  ranks : HeckeRanks F E A
  below : ranks.Below N
  transfer : HeckeTransfer (D.X site).U (D.X site).D Z.U Z.D
  rigid : P.Rigid
  cycles : ∀ᶠ v in cofinite, ∀ hv : v ∉ Z.U.bad, Nonempty (HeckeFrobeniusBlocks.Cycles P hv)
  opposite : HeckeBlockRadius.Opposite P
  selections : ∀ S h, HeckeBlockSources.Selections P ranks model.H (model.discrete.level S h)
    transfer.transfer.val

attribute [instance] OrdinaryOrigin.affine OrdinaryOrigin.finiteType

namespace OrdinaryOrigin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {N : ℕ} (O : OrdinaryOrigin.{d,b,p,q,z} F E N)

abbrev X := O.D.X O.site

/-- Consequences of the ordinary model at all ambient parameters, before
choosing an auxiliary assembly or a complementary test. -/
structure Ready : Prop where
  separates : O.P.Separates
  injective : Function.Injective O.P.c
  stabilizes : O.principal.system.Stabilizes (O.D.C O.site).invariant (O.D.R O.site)
    O.principal.forms
  counted : Nonempty (CountedDiscreteSpectrum O.ordinary.smooth
    (canonicalL2RightAction F O.X.G centralSplitTorusCharacter.{0} O.model.discrete.reductive))
  sources : ∀ S h (ψ : LinearParameters O.A N),
    let M := O.model.discrete.level S h
    O.model.H.AtRadius M (O.P.t ψ) ((O.D.C O.site).invariant (O.P.t ψ)) ∧
      O.model.H.Sources O.P O.ranks M O.transfer.transfer.val (O.P.t ψ) (O.P.c ψ)

end OrdinaryOrigin
end Late

/-- Assemble the connected stabilization, spectral count, radius comparison
and proper inducing sources from the ordinary recursion and block data. -/
def OutsideModelStatement : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {N : ℕ} (O : Late.OrdinaryOrigin.{d,b,p,q,z} F E N), O.Ready

end Langlands.Endoscopy.Classification
