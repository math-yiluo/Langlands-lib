import Langlands.Endoscopy.CoTempered.MixedHeadOrders
import Langlands.Endoscopy.CoTempered.MixedHeadExtension
import Langlands.Endoscopy.CoTempered.MixedAllRows

/-! # From a selected mixed order to the split-plane application -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open MixedComponentSelectionTable MainDiagram MixedScalar SmoothRep MixedRealization MixedPlane
open scoped Classical
universe u g r i o w t v k a l h m y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ n f₂ s₂
set_option maxHeartbeats 6500000
namespace MixedHead

/-- The order, comparison and extension lemmas at the common universes. -/
structure ApplicationLemmas : Prop where
  build : MixedHeadOrdersStatement.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,f₂,s₂}
  order : OrderLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,m,f₂,s₂}
  extend : MixedHeadExtensionStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f₂,s₂,m}
  positive : MixedComponentPositiveStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h}
  replace : MixedReplacementStatement.{w}
  endpoint : MixedComponentEndpointRowStatement.{t,v,k,i,g,max g r,o,w}
  ambient : JacquetAmbientStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h}
  applyRows : MixedAllRows.Applications.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,f₂,s₂}

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {A : MixedScalar.Coordinates L c C}
    {P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl)}

/-- Refined induction geometry at a compatible marking and the second
Jacquet product in good type when the distinguished block is distinct
or shorter. The comparison on the ambient packet is separate. -/
def Marked (N : P.p.Counts) {x d : Key K}
    (I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h}
      c C id rfl rfl P.p.residual P.q.residual x d) (R : c.blocks.WeilFamily) : Prop :=
  ∀ (s : MixedComponentSelect.FamilySelected I)
    (M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N s.occ)
    (j : N.Summand (((L.table K).packet P.p.residual).label s.occ))
    (X : StarData.{u,g,max g r,i,o}) (T : StarKeyData X (L.table K) P.p)
    (mark : StarMarked (L.ops K) S T N ⟨s.occ,j⟩) (paired : X.I.act.IntertwiningMap X.I.act)
    (E : MixedGamma.Expansion c.X C X),
    M.b = A.b → MixedComponentProducts.FamilyFirst.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f} s M →
    X.factors = M.factors → mark.hnt.m₀ = M.m →
    HEq paired ((L.ops K).blockOp P.p T.one T.j P.p.flipAll
      (((L.table K).packet P.p.residual).toSupport s.occ)).selfMap →
    X.residual = c.X.D.residual → HEq X.eτ c.X.D.eτ →
    mark.ordinary.key = c.mark.ordinary.key → HEq mark.ordinary.occ c.mark.ordinary.occ →
    mark.ρ = c.mark.ρ →
    SimConj (fun t => (E.A.val t).val) (arthurBlock (R.rep C.ρ) (C.d - 1).toPNat' 2) →
    StarRefinedAt.{u,g,r,i,o,t,v,k,a,l,b₁,e₁,j₂,m₁,s₁} L T mark.hnt paired ∧
    ((L.table K).C.goodType ((L.table K).P c.key).group (c.pres.gl c.T.j) →
      (c.X.block ≠ C.ρ ∨ c.X.D.b < C.d) →
      MixedComponentProducts.FamilySecond.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f,j₁,z₂} s M X
        (N.matchOcc ⟨s.occ,j⟩))

variable {e x z : Key K} {p : (L.table K).Presentation e}
    {U : Rows P.q p x z (MixedShift.replacement c.X C id rfl rfl).blocks A.names.block}
    {T : JacquetTable (L.table K) W} {I : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    {E : Type f₂} [Field E] [TopologicalSpace E] (Hj : TableJacquetData (L.table K) E W)
    (Ω : MixedTail.Scope T.spectrum) (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I)

/-- Common comparison data before choosing an inner reordering. In good
type the scalar source fixes the duality and the two marked generators,
without a Jacquet extension or a family table. -/
structure Auxiliary (R : c.blocks.WeilFamily) where
  geometry : Geometry.{u,g,r,i,o,w,t,v,k,a,l,h,m,f₂,s₂} Hj Ω D
  models : ∀ Y : Prepared D Ω, MixedOrders.Models.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P Y.result.input
  images : ∀ {H : P.q.Counts}, (L.ops K).Realizes P.q H → D.Images H
  existence : ∀ {N : P.p.Counts}, (L.ops K).Realizes P.p N →
    ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b
  marked : ∀ (Y : Prepared D Ω) {N : P.p.Counts}, (L.ops K).Realizes P.p N →
    Marked.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,b₁,e₁,j₂,m₁,s₁} (P := P) N Y.result.input R
  outer : Outer D
  source : (L.table K).C.goodType ((L.table K).P c.key).group (c.pres.gl c.T.j) →
    MixedAllRows.Source.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} P D.swap.dual (fun Q =>
      Moves (P := P) Q ∧ ∀ π, HEq (Q.dual π) (D.swap.dual.dual _ π))
end MixedHead
open MixedHead

/-- At the plane, use the prescribed weight on the identity component and
the bottom comparison alone on the augmented chain. -/
def MixedHeadPlaneStatement : Prop :=
  ApplicationLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,f₂,s₂} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {A : MixedScalar.Coordinates L c C}
    {P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl)}
    {j : Fin P.q.t} (b : InnerKeys P.q j) {e : Key K} {p : (L.table K).Presentation e}
    {U : Rows P.q p b.base b.z (MixedShift.replacement c.X C id rfl rfl).blocks A.names.block}
    {T : JacquetTable (L.table K) W} {I : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    {E : Type f₂} [Field E] [TopologicalSpace E] (Hj : TableJacquetData (L.table K) E W)
    (Ω : MixedTail.Scope T.spectrum) (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I)
    (R : c.blocks.WeilFamily)
    (Z : MixedHead.Auxiliary.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,f₂,s₂} Hj Ω D R)
    (B : Conditions P b) (weight : b.Weight),
    C.CaseC → C.d = 2 → C.t = 2 → L.PacketInput c.key.G →
    MixedOrders.Results.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P R →
    (∀ i, Reordering (L.ops K) P.q (D.F.standard i) (((L.table K).group b.z).binaryInduced weight.χ)
      ((L.table K).packet b.z).label D.V.standard) →
    (∀ C' : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
        (T.system.cotValue (Z.outer.amb.dual c.y.2)),
      C'.ρ = C.ρ → C'.d = C.d → C'.t = C.t → C'.m = C.m → C'.CaseC →
      Nonempty (Bottom Hj Ω C' (Z.outer.amb.dual c.y.2) I)) →
    B.ComponentRows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} weight

#check MixedHeadPlaneStatement
end Langlands.Endoscopy.CoTempered
