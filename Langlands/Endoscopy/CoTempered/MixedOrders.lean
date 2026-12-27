import Langlands.Endoscopy.CoTempered.MixedUnpacking
import Langlands.Endoscopy.CoTempered.MixedRetained
import Langlands.Endoscopy.CoTempered.MixedPlaneComponentOrder
import Langlands.Endoscopy.CoTempered.MixedComponentLiftFamily

/-! # One selected product for the two mixed induction orders -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter MixedPlane
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f
set_option maxHeartbeats 3500000

namespace MixedOrders
variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {A : MixedScalar.Coordinates L c C}
    (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl))

/-- The induction model and product are required only over a selected
occurrence. The product is for the same family as the transpositions. -/
def Models {base d : Key K} (I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h}
    c C id rfl rfl P.p.residual P.q.residual base d) : Prop :=
  ∀ s : MixedComponentSelect.FamilySelected I,
    ∃ M : MixedUnpacking.Models.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} s A.b,
      ComponentProduct.{u,g,r,i,o,w,t,v,k,a,l,h,f} P I s M.D

/-- A selected order for the plane construction, unique at the level of
the selection, with the resulting orders for an ordinary inner presentation. -/
structure Results (U : c.blocks.WeilFamily) : Prop where
  prepare : ∀ {base d : Key K} (I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h}
    c C id rfl rfl P.p.residual P.q.residual base d),
    d.G = P.q.residual.G → (L.table K).TemperedMembers d →
    (∀ τ, JacquetOccurrence.Outside I.T C.ρ τ) →
    (∀ v, I.T.jac C.ρ (C.t+2) (I.L v) = I.L (I.T.jac C.ρ (C.t+2) v)) →
    Models.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P I →
    Subsingleton (MixedComponentSelect.FamilySelected I) ∧
      Nonempty (ComponentOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P I U)
  ordinary : ∀ (N : P.p.Counts) {H : P.q.Counts} {z : Key K} {p : (L.table K).Presentation z}
    {Z : p.Counts} (D : StarMixedModels (L.ops K) P.p N P.q H p Z
      (MixedShift.replacement c.X C id rfl rfl).blocks)
    (I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h}
      c C id rfl rfl P.p.residual P.q.residual p.residual D.d),
    Subsingleton (MixedComponentSelect.FamilySelected I) →
    ComponentOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P I U →
    MixedComponentLift.FamilyOrders.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N D I A.b U.rep
end MixedOrders

/-- Construct both kinds of order for the smaller packet from the original
parameter data, the selected negative induction models and the Jacquet product. -/
def MixedOrdersStatement : Prop :=
  MixedUnpackingStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} →
  MixedRetainedStatement.{u,g,r,i,o,w,t,v,k,a,l} → MixedReplacementStatement.{w} →
  MixedPrefixStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h} →
  MixedComponentEmbeddingFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h} → InitialTranspositionsStatement.{g,r} →
  DirectSumLStatement.{u} → InitialWeilMatchStatement.{u,w} →
  MixedComponentSelectFamilyStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h} →
  LocalIndependenceStatement.{t,v,k,i,g,max g r,o} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} (A : MixedScalar.Coordinates L c C)
    (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl)) (U : c.blocks.WeilFamily),
    C.CaseC → L.PacketInput c.key.G →
    SegmentCoordinates S c.X.D.factors.lift c.mark.ordinary.weil c.mark.ordinary.segment →
    JacquetInduction.Original.{u,g,r,i,o,w,t,v,k,a,l} c U →
    MixedOrders.Results.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P U

#check MixedOrdersStatement
end Langlands.Endoscopy.CoTempered
