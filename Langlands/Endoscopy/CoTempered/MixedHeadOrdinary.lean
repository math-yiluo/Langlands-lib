import Langlands.Endoscopy.CoTempered.MixedHeadPlane
import Langlands.Endoscopy.CoTempered.MixedComponentComparisonRows

/-! # Realizing the ordinary inner presentation with the selected order -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open MixedComponentSelectionTable MainDiagram MixedScalar SmoothRep MixedRealization MixedPlane
open scoped Classical
universe u g r i o w t v k a l h m y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ n f₂ s₂
set_option maxHeartbeats 7500000
namespace MixedHead
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {A : MixedScalar.Coordinates L c C}
    {P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl)}
    {j : Fin P.q.t} (b : InnerPresentation P.q j
      ((remainder (MixedShift.replacement c.X C id rfl rfl)).map A.names.block))
    {e : Key K} {p : (L.table K).Presentation e}
    {U : Rows P.q p b.p.residual b.z (MixedShift.replacement c.X C id rfl rfl).blocks A.names.block}
    {T : JacquetTable (L.table K) W} {I : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    {E : Type f₂} [Field E] [TopologicalSpace E] (Hj : TableJacquetData (L.table K) E W)
    (Ω : MixedTail.Scope T.spectrum) (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I)
    (O : Outer D)
local notation "B₀" => L.table K

/-- Additional geometry for an ordinary inner presentation. In good type,
the augmented segment and the marked positive line are used in different
ranges of the distinguished block. -/
structure OrdinaryGeometry : Prop where
  aligned : U.Aligned b.p
  reorder : ∀ {Z₀ : b.p.Counts}, (L.ops K).Realizes b.p Z₀ →
    Nonempty (∀ j, Reordering (L.ops K) P.q (D.F.standard j)
      ((L.ops K).ind b.p (((B₀).packet b.p.residual).toSupport j))
      (Z₀.label (((B₀).packet b.p.residual).label j)) (fun k => D.V.standard (Z₀.matchOcc ⟨j,k⟩)))
  previous : T.Previous
  negative : (B₀).C.goodType ((B₀).P c.key).group (c.pres.gl c.T.j) →
    ∃ (p₀ : ℕ) (_ : Fact p₀.Prime) (F : PadicField.{u} p₀) (H : F.TopologicalData),
      Nonempty (JacquetNegative.{u,g,max g r,i,o,w,t,v,k,a,l,h,u,f} (T := T) D.swap F H)
  sub : ∀ (G : (B₀).C.G) (π : (B₀).S.Irr G) (m : HalfMultisegment Λ) (G' : LocalGroup.{g})
      (τ : G'.Irr.{g,max g r}), S.IsStandardModule (H := (B₀).Y.group G) π m τ →
        S.Embeds (H := (B₀).Y.group G) π m τ
  segment : (B₀).C.goodType ((B₀).P c.key).group (c.pres.gl c.T.j) →
    (c.X.block ≠ C.ρ ∨ c.X.D.b < C.d) →
    ∀ C' : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
        (T.system.cotValue (O.amb.dual c.y.2)),
      C'.ρ = C.ρ → C'.d = C.d → C'.t = C.t → C'.m = C.m → C'.CaseC →
      Nonempty (MixedSelectionTable.Segment T Hj Ω C' (O.amb.dual c.y.2) I)
  line : (B₀).C.goodType ((B₀).P c.key).group (c.pres.gl c.T.j) → c.X.block = C.ρ → C.t ≤ c.X.D.b →
    ∀ (Y : Prepared D Ω) {N : P.p.Counts} {H : P.q.Counts} {Z₀ : b.p.Counts}
      (act : MixedAction (L.ops K) P.p N P.q H b.p Z₀ (MixedShift.replacement c.X C id rfl rfl).blocks),
    act.F = D.F → Nonempty (MixedComponentTableAssembly.Line act T Ω c.pres.residual.G I Y.choices.fiber)
end MixedHead
open MixedHead

/-- The application for an ordinary inner presentation. The order and
realizations use the same Weil coordinates and the same Jacquet input. -/
def MixedHeadOrdinaryStatement : Prop :=
  ApplicationLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,f₂,s₂} →
  MixedComponentTableModelStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,max g r,y₁,z₁} →
  MixedComponentTopFamilyStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {A : MixedScalar.Coordinates L c C}
    {P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl)}
    {j : Fin P.q.t} (b : InnerPresentation P.q j
      ((remainder (MixedShift.replacement c.X C id rfl rfl)).map A.names.block))
    {e : Key K} {p : (L.table K).Presentation e}
    {U : Rows P.q p b.p.residual b.z (MixedShift.replacement c.X C id rfl rfl).blocks A.names.block}
    {T : JacquetTable (L.table K) W} {I : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    {E : Type f₂} [Field E] [TopologicalSpace E] (Hj : TableJacquetData (L.table K) E W)
    (Ω : MixedTail.Scope T.spectrum) (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I)
    (R : c.blocks.WeilFamily)
    (Z : MixedHead.Auxiliary.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,f₂,s₂} Hj Ω D R), C.CaseC → StandardRange (L.table K) → BinaryTempered V → L.PacketInput c.key.G →
    L.ComponentTemperedInput c.key.G →
    @Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L K Λ S W _ ok c C A = R.rep →
    MixedOrders.Results.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P R →
    OrdinaryGeometry.{u,g,r,i,o,w,t,v,k,a,l,h,m,f,f₂} b Hj Ω D Z.outer →
    ComponentOrdinaryRows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} A P b

#check MixedHeadOrdinaryStatement
end Langlands.Endoscopy.CoTempered
