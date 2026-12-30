import Langlands.Endoscopy.GlobalPacket.Exhaustion.EllipticTransfer

/-! # Stable rows away from the transferred support -/


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 5800
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Langlands.HarmonicAnalysis Langlands.Stabilization.StandardModel Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter FibreComparison
open Langlands.Endoscopy.Parameter.GlobalGL Packet
open Langlands.Stabilization
universe s v p r g d w m n k
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

/-- The datum groups are retained even when there are no lifts. A stable
label in the support of the matching test must transfer away from `c`. -/
def AbsentTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (M : LocalPacket.{v,p,r,g,d,w} X) {Q : Type} (q : ↥(X.U.CA X.D) → Q) (c : Q)
    {J : Type} (B : HeckeSystem X J) (Y : B.Classes) (σ : HeckeData.Symmetries F X.G)
    (S : Finset (FinitePlace F)),
    IsEmpty M.C → (∀ x : M.Γ, x + x = 0) →
    ∀ (O : ↥(B.active S) → Type m) [∀ e, Group (O e)] [∀ e, Finite (O e)]
      (d : ↥(B.active S) → ℕ),
      (∀ e : B.active S, B.iota e.val = (d e : ℂ)⁻¹ * (Nat.card (O e) : ℂ)⁻¹) →
      (∀ (l : X.Level S), l.val ∈ X.D.symmetric σ → ∀ e ∈ B.active S,
        ∃ y, (B.M e).Matches (includeLevel l) y ∧
          ∀ i ∈ (Y e y).support, q ((B.M e).T.transfer.val i) ≠ c) →
      ∀ N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces M.S₀),
        M.StableAt.{v,p,r,g,d,w,m,n,k} q c B Y σ N S

end Langlands.Endoscopy.GlobalPacket.Exhaustion
