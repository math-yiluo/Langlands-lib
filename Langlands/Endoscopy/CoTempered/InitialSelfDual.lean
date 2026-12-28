import Langlands.Endoscopy.CoTempered.StarField
import Langlands.Endoscopy.CoTempered.StarInitialRows
import Langlands.Endoscopy.CoTempered.AubertGLReflectionStatement
import Langlands.LocalFactor.BrauerKernel.Trace

/-! # Conjugate duality of the lines used at exponent zero -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter MainDiagram GeneralLinear ECR AubertLevi
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open scoped Classical
universe u g r i o w t v k a l e

/-- The second name has the Weil trace of the conjugate dual of the first. -/
def InitialDualTrace (X : StarFactors.{u}) {W : Type w}
    (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup X.F X.E)) (b b' : W) : Prop :=
  ∀ w, traceFunction (representative (basis b')) w =
    traceFunction (representative (basis b)) (((weilAction X.lift).c w)⁻¹)

/-- Detect conjugate self-duality on the marked line and on all lines of good
packet occurrences, then identify the reflected GL representation using compatibility
of the attachment with the conjugate dual. -/
def InitialSelfDualStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators} {W : Type w}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (_M : StarFieldModels (c.X.D.factors.place c.T.base) B) (L : TableLabels B W),
    (∀ x : TableOcc B, ∃ e : StarCoordinates c.X.D.factors x.key.G c.T.base,
      Nonempty (TemperedBlockLabels L c.blocks.basis x.key e)) →
    ∀ b, (b = c.X.block ∨ ∃ x : TableOcc B, ∃ d, (b,d) ∈ x.param L) →
      let dual := InitialDualTrace c.X.D.factors c.blocks.basis
      (∀ b', dual b b' ↔ b' = b) ∧
      ∀ {E : Type e} [Field E] [TopologicalSpace E] (D : TableJacquetData B E W)
        (cE : E ≃+* E) (hc : Continuous cE) (hc' : Continuous cE.symm)
        (att : W → ∀ n, SmoothRep.{0,e,r} ℂ (GeneralLinear n E) → Prop),
        D.AttachedRank att →
        (∀ z n A, att z n A → ∃ z', dual z z' ∧
          att z' n (SmoothRep.pullback (dualAction n cE hc hc') A)) →
        ∀ A, att b (D.rank b) A → Nonempty ((SmoothRep.pullback
          (dualAction (D.rank b) cE hc hc') A).representation.Equiv A.representation)

end Langlands.Endoscopy.CoTempered
