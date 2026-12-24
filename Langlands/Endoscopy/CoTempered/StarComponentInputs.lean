import Langlands.Endoscopy.CoTempered.StarOrderedApplication
import Langlands.Endoscopy.Classification.ComponentSystem

/-! # Bounded input for the component packet theorem -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketCoordinates GenericIntertwining
open scoped Classical
open PacketTable.Transfers Tempered
section
universe t v k i g r o a s

/-- Consequences available before scalar induction, on the same assignment
used to form the presentation and the two normalized operators. -/
structure StarComponentInputs {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,r,o,a} V) (G : Index (Quadratic V))
    (U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,s} (L.table G.extension) G.degree) : Prop where
  packet : L.PacketInput G
  tempered : L.ComponentTemperedInput G
  pairings : StarTablePairings L G
  assigned : U.Assigned
  top : ∀ ψ, G.CoTempered ψ → (L.transfer G.extension).ECR2 (G.key ψ)
  residual : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    p.residual.G.CoTempered p.residual.ψ ∧
    ∀ s, Generic.ProductECR (L.table G.extension) ((L.table G.extension).packet p.residual)
      ((L.transfer G.extension).E p.residual s)
  normalization : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    Normalized (L.ops G.extension) p ∧ ResidualScalars (L.ops G.extension) p
  free : ∀ (x : Key G.extension), InRange G x → ((L.table G.extension).packet x).MultiplicityFree
  compatible : ∀ (x : Key G.extension), InRange G x → (L.ops G.extension).Compatible x

end

universe u v w i g r o a

/-- Restrict the packet and component tempered hypotheses to a degree cap. -/
def StarComponentInputsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (N : ℕ), G.degree ≤ N →
    (L.PacketInput G → (StarBounded.cut N L).PacketInput G) ∧
    (L.ComponentTemperedInput G → (StarBounded.cut N L).ComponentTemperedInput G)

end Langlands.Endoscopy.CoTempered
