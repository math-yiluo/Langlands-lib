import Langlands.Endoscopy.CoTempered.MixedImageOrders
import Langlands.Endoscopy.CoTempered.MixedImageScope
import Langlands.Endoscopy.CoTempered.PairOccurrence.MixedPlaneRestriction

/-! # Ordinary and split-plane comparisons on the invariant image -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open MixedComponentSelectionTable MainDiagram MixedScalar SmoothRep MixedRealization MixedPlane
open scoped Classical
universe u g r i o w t v k a l h m y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ f₂ s₂
set_option maxHeartbeats 7500000
open MixedHead
namespace MixedImageComparison

/-- The general implications for preparing a row, computing the Jacquet
products and constructing the diagonal presentation. -/
structure Lemmas : Prop where
  build : MixedImageOrdersStatement.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,f₂,s₂}
  order : MixedImageOrders.Lemmas.{u,g,r,i,o,w,t,v,k,a,l,h,m,f₂,s₂}
  positive : MixedComponentPositiveStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h}
  replace : MixedReplacementStatement.{w}
  endpoint : MixedComponentEndpointRowStatement.{t,v,k,i,g,max g r,o,w}
  ambient : JacquetAmbientStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h}
  table : MixedComponentTableModelStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,max g r,y₁,z₁}
  tops : MixedComponentTopFamilyStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f}
  rows : MixedHeadRowsStatement.{u,g,max g r,i,o,w,t,v,k,a,l,u}
  diagonal : MixedDiagonalKeysStatement.{u,g,max g r,i,o,w,t,v,k,a,l,u}
  present : MixedPresentationStatement.{t,v,k,i,g,max g r,o}
  places : MixedHeadPlacesStatement.{t,v,k,i}
  maps : MixedHeadMapsStatement.{t,v,k,i,w}

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {A : MixedScalar.Coordinates L c C}
    {P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl)}
variable {e x z : Key K} {p : (L.table K).Presentation e}
    {U : Rows P.q p x z (MixedShift.replacement c.X C id rfl rfl).blocks A.names.block}
    {T : JacquetTable (L.table K) W} {I : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    {E : Type f₂} [Field E] [TopologicalSpace E] (Hj : TableJacquetData (L.table K) E W)
    (Ω : MixedTail.Scope T.spectrum) (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I)

/-- Data shared by the ordinary and split-plane rows, for the fixed duality. -/
structure Row (R : c.blocks.WeilFamily) (J : (L.table K).Duality) where
  same : J = D.swap.dual
  geometry : MixedImageOrders.Geometry.{u,g,r,i,o,w,t,v,k,a,l,h,m,f₂,s₂} Hj Ω D
  models : ∀ Y : Prepared D Ω, MixedOrders.Models.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P Y.result.input
  images : ∀ {H : P.q.Counts}, (L.ops K).Realizes P.q H → D.Images H
  existence : ∀ {N : P.p.Counts}, (L.ops K).Realizes P.p N →
    ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b
  marked : ∀ (Y : Prepared D Ω) {N : P.p.Counts}, (L.ops K).Realizes P.p N →
    Marked.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,b₁,e₁,j₂,m₁,s₁} (P := P) N Y.result.input R
end

section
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

/-- Additional inputs in good type. The off-line or shorter case uses a
segment at the enlarged occurrence. The long coincident case uses the line. -/
structure Extra : Prop where
  previous : T.Previous
  negative : ∃ (p₀ : ℕ) (_ : Fact p₀.Prime) (F : PadicField.{u} p₀) (H : F.TopologicalData),
      Nonempty (JacquetNegative.{u,g,max g r,i,o,w,t,v,k,a,l,h,u,f} (T := T) D.swap F H)
  sub : ∀ (G : (B₀).C.G) (π : (B₀).S.Irr G) (m : HalfMultisegment Λ) (G' : LocalGroup.{g})
      (τ : G'.Irr.{g,max g r}), S.IsStandardModule (H := (B₀).Y.group G) π m τ →
        S.Embeds (H := (B₀).Y.group G) π m τ
  segment : (c.X.block ≠ C.ρ ∨ c.X.D.b < C.d) →
    ∀ C' : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
        (T.system.cotValue (O.amb.dual c.y.2)),
      C'.ρ = C.ρ → C'.d = C.d → C'.t = C.t → C'.m = C.m → C'.CaseC →
      Nonempty (PairOccurrence.MixedSelectionTable.Segment T Hj Ω C' (O.amb.dual c.y.2) I)
  line : c.X.block = C.ρ → C.t ≤ c.X.D.b →
    ∀ (Y : Prepared D Ω) {N : P.p.Counts} {H : P.q.Counts} {Z₀ : b.p.Counts}
      (act : MixedAction (L.ops K) P.p N P.q H b.p Z₀ (MixedShift.replacement c.X C id rfl rfl).blocks),
    act.F = D.F → Nonempty (MixedComponentTableAssembly.Line act T Ω c.pres.residual.G I Y.choices.fiber)
end

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {A : MixedScalar.Coordinates L c C}
    (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl))
    {T : JacquetTable (L.table K) W} {E : Type f₂} [Field E] [TopologicalSpace E]
    (Hj : TableJacquetData (L.table K) E W) (Ω : MixedTail.Scope T.spectrum) (R : c.blocks.WeilFamily)
    (J : (L.table K).Duality)
local notation "B₀" => L.table K

/-- Both sets of rows use the same Jacquet data and duality. -/
structure Comparisons : Prop where
  ordinary : ∀ {e : Key K} (p : (B₀).Presentation e), SameDiagonal P p →
    ∀ j (b : InnerPresentation P.q j
      ((remainder (MixedShift.replacement c.X C id rfl rfl)).map A.names.block))
      (U : Rows P.q p b.p.residual b.z (MixedShift.replacement c.X C id rfl rfl).blocks A.names.block),
    U.Aligned b.p → ∃ (I : Module.End ℕ (TableIrr (B₀) →₀ ℕ)) (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I),
      Nonempty (Row.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,b₁,e₁,j₂,m₁,s₁,f₂,s₂} Hj Ω D R J) ∧
      (∀ {Z₀ : b.p.Counts}, (L.ops K).Realizes b.p Z₀ →
        Nonempty (∀ j, Reordering (L.ops K) P.q (D.F.standard j)
          ((L.ops K).ind b.p (((B₀).packet b.p.residual).toSupport j))
          (Z₀.label (((B₀).packet b.p.residual).label j)) (fun k => D.V.standard (Z₀.matchOcc ⟨j,k⟩)))) ∧
      ((B₀).C.goodType ((B₀).P c.key).group (c.pres.gl c.T.j) →
        ∃ O : Outer D, Extra.{u,g,r,i,o,w,t,v,k,a,l,h,m,f,f₂} b Hj Ω D O)
  plane : c.X.D.b = 1 → C.d = 2 → C.t = 2 →
    natBlocks (MixedShift.replacement c.X C id rfl rfl).blocks.base = 0 →
    ∀ {e : Key K} (p : (B₀).Presentation e), SameDiagonal P p →
    ∀ j (b : InnerKeys P.q j), b.z.G = Index.splitEven 1 → Conditions P b →
    ∀ (weight : b.Weight)
      (U : Rows P.q p b.base b.z (MixedShift.replacement c.X C id rfl rfl).blocks A.names.block),
    ∃ (I : Module.End ℕ (TableIrr (B₀) →₀ ℕ)) (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I)
      (_Z : Row.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,b₁,e₁,j₂,m₁,s₁,f₂,s₂} Hj Ω D R J) (O : Outer D),
      Nonempty (∀ i, Reordering (L.ops K) P.q (D.F.standard i) (((B₀).group b.z).binaryInduced weight.χ)
        ((B₀).packet b.z).label D.V.standard) ∧
      ∀ C' : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
          (T.system.cotValue (O.amb.dual c.y.2)),
        C'.ρ = C.ρ → C'.d = C.d → C'.t = C.t → C'.m = C.m → C'.CaseC →
        Nonempty (PairOccurrence.MixedPlane.Bottom Hj Ω C' (O.amb.dual c.y.2) I)
end
end MixedImageComparison

/-- Use the common comparison on the invariant image at every selected
member, for the ordinary and the split-plane inner presentation. -/
def MixedImageComparisonStatement : Prop :=
  MixedImageComparison.Lemmas.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,f₂,s₂} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {A : MixedScalar.Coordinates L c C}
    (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl))
    {T : JacquetTable (L.table K) W} {E : Type f₂} [Field E] [TopologicalSpace E]
    (Hj : TableJacquetData (L.table K) E W) (Ω : MixedTail.Scope T.spectrum) (R : c.blocks.WeilFamily)
    (J : (L.table K).Duality)
    {Y : Type u} [Group Y] [TopologicalSpace Y]
    {ρ : ∀ b, ARep nonarchimedean Y ((L.table K).C.dim b)}
    (M : (L.table K).TensorCatalog ρ), (∃ line : W → M.T, ∀ z, M.shape (A.names.block z) = (line z.1,z.2)) →
    C.CaseC → StandardRange (L.table K) → BinaryTempered V → L.PacketInput c.key.G →
    L.ComponentTemperedInput c.key.G → PacketCoordinates.Normalized (L.ops K) P.p →
    @Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L K Λ S W _ ok c C A = R.rep →
    MixedOrders.Results.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P R →
    (∀ {e x y : Key K} {p : (L.table K).Presentation e}
      {O : Rows P.q p x y (MixedShift.replacement c.X C id rfl rfl).blocks A.names.block}
      {I : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
      (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P O T I),
      J = D.swap.dual → e.G.Tempered e.ψ →
      (L.table K).C.goodType ((L.table K).P c.key).group (c.pres.gl c.T.j) →
      MixedImageScope.Source.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul} P D.swap.dual) →
    MixedImageComparison.Comparisons.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,b₁,e₁,j₂,m₁,s₁,f₂,s₂} P Hj Ω R J →
    ComponentComparisonRows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} A P

#check MixedImageComparisonStatement
end Langlands.Endoscopy.CoTempered
