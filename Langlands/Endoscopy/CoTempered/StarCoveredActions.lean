import Langlands.Endoscopy.CoTempered.ComponentStarRows
import Langlands.Endoscopy.CoTempered.StarDirectApplication

/-! # Covered one-factor tests and distinguished actions on the bounded table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates Tempered
open PacketTable.Transfers LocalGroup.OrderedOrbits OrderedSwap
open scoped Classical

universe g r i o w t v k a l s e₁ h z₂ j₃ d m₁ n₁ f₁ q₁ j₂ z₁ s₂ s₃ z₄
set_option maxHeartbeats 8000000

/-- The tests and the distinguished action only use the packet inputs at the
bounded degree and the relevant alternative at each realized count. -/
def StarCoveredActionsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V) (G : Index (Quadratic V)),
    L.ComponentTemperedInput G → StarTablePairings L G →
    StarSpectral.InRange (L.transfer G.extension) G.degree → StandardRange (L.table G.extension) →
    ∀ {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}
      (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) r,o,s} (L.table G.extension) G.degree),
    StarRowModels.{g,g,max (g+1) r,i,o,t,v,k,a,l,s} (L := L) (G := G) U A →
    ∀ (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    let U' := StarBounded.family U
    StarComponentInputs R G U' →
    (∀ (x : Key G.extension), InRange G x → ∀ p : (R.table G.extension).Presentation x,
      p.t = 1 → ∀ (N : p.Counts), (R.ops G.extension).Realizes p N →
      StarDiagramCoverage.{g,g,max (g+1) r,i,o,t,v,k,a,l,e₁,h,z₂,j₃,d,m₁,n₁} R F N
        (StarDirectModels.{g,g,max (g+1) r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,z₄} R G F U' W)) →
    (∀ x : Key G.extension, InRange G x → CoveredStarTestsAt R F x) ∧
    ∀ x : Key G.extension, InRange G x → StarDistinguishedAt R x

end Langlands.Endoscopy.CoTempered
