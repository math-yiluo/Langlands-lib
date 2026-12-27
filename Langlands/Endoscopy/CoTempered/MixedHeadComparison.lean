import Langlands.Endoscopy.CoTempered.MixedHeadOrdinary

/-! # Comparison rows for both types of the distinguished block -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open MixedComponentSelectionTable MainDiagram MixedScalar SmoothRep MixedRealization MixedPlane
open scoped Classical
universe u g r i o w t v k a l h m y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ n f₂ s₂
set_option maxHeartbeats 7500000
namespace MixedHead

/-- The implications for constructing the common diagonal presentation and
for applying the two inner comparisons. -/
structure ComparisonLemmas : Prop where
  apps : ApplicationLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,f₂,s₂}
  table : MixedComponentTableModelStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,max g r,y₁,z₁}
  tops : MixedComponentTopFamilyStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f}
  ordinary : MixedHeadOrdinaryStatement.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,f₂,s₂}
  plane : MixedHeadPlaneStatement.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,f₂,s₂}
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
    {j : Fin P.q.t} (b : InnerPresentation P.q j
      ((remainder (MixedShift.replacement c.X C id rfl rfl)).map A.names.block))
    {e : Key K} {p : (L.table K).Presentation e}
    {U : Rows P.q p b.p.residual b.z (MixedShift.replacement c.X C id rfl rfl).blocks A.names.block}
    {T : JacquetTable (L.table K) W} {I : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    {E : Type f₂} [Field E] [TopologicalSpace E] (Hj : TableJacquetData (L.table K) E W)
    (Ω : MixedTail.Scope T.spectrum) (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I)
    (R : c.blocks.WeilFamily)
local notation "B₀" => L.table K

/-- The additional comparison on the enlarged group in good type. -/
def Enlarged : Prop :=
  (B₀).C.goodType ((B₀).P c.key).group (c.pres.gl c.T.j) →
    ∃ O : Outer D, OrdinaryGeometry.{u,g,r,i,o,w,t,v,k,a,l,h,m,f,f₂} b Hj Ω D O ∧
    MixedAllRows.Source.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} P D.swap.dual (fun Q =>
      Moves (P := P) Q ∧ ∀ π, HEq (Q.dual π) (D.swap.dual.dual _ π))

/-- The inner reordering and the marked models apply in both types. Only
good type requires the comparison on the enlarged Jacquet table. -/
def InnerData : Prop :=
  Nonempty (Geometry.{u,g,r,i,o,w,t,v,k,a,l,h,m,f₂,s₂} Hj Ω D) ∧
  (∀ Y : Prepared D Ω, MixedOrders.Models.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P Y.result.input) ∧
  (∀ {H : P.q.Counts}, (L.ops K).Realizes P.q H → D.Images H) ∧
  (∀ {N : P.p.Counts}, (L.ops K).Realizes P.p N →
    ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b) ∧
  (∀ (Y : Prepared D Ω) {N : P.p.Counts}, (L.ops K).Realizes P.p N →
    Marked.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,b₁,e₁,j₂,m₁,s₁} (P := P) N Y.result.input R) ∧
  (∀ {Z₀ : b.p.Counts}, (L.ops K).Realizes b.p Z₀ →
    Nonempty (∀ j, Reordering (L.ops K) P.q (D.F.standard j)
      ((L.ops K).ind b.p (((B₀).packet b.p.residual).toSupport j))
      (Z₀.label (((B₀).packet b.p.residual).label j)) (fun k => D.V.standard (Z₀.matchOcc ⟨j,k⟩)))) ∧
  (Enlarged.{u,g,r,i,o,w,t,v,k,a,l,h,m,f,uc,ul,n,f₂} b Hj Ω D)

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
local notation "B₀" => L.table K

/-- The diagonal presentation has the same single GL factor and the same
groups as the mixed presentation, with both keys tempered. -/
def SameDiagonal {e : Key K} (p : (B₀).Presentation e) : Prop :=
  p.t = 1 ∧ (∀ j k, p.gl j = P.q.gl k) ∧ e.G = P.y.G ∧ p.residual.G = P.q.residual.G ∧
    p.residual.G.Tempered p.residual.ψ ∧ e.G.Tempered e.ψ

/-- Supply the models on the rows of a common diagonal presentation.
The exceptional branch uses only an empty base and the specified weight. -/
structure Comparisons : Prop where
  ordinary : ∀ {e : Key K} (p : (B₀).Presentation e), SameDiagonal P p →
    ∀ j (b : InnerPresentation P.q j
      ((remainder (MixedShift.replacement c.X C id rfl rfl)).map A.names.block))
      (U : Rows P.q p b.p.residual b.z (MixedShift.replacement c.X C id rfl rfl).blocks A.names.block),
    U.Aligned b.p → ∃ (I : Module.End ℕ (TableIrr (B₀) →₀ ℕ)) (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I),
      InnerData.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,f₂,s₂} b Hj Ω D R
  plane : c.X.D.b = 1 → C.d = 2 → C.t = 2 →
    natBlocks (MixedShift.replacement c.X C id rfl rfl).blocks.base = 0 →
    ∀ {e : Key K} (p : (B₀).Presentation e), SameDiagonal P p →
    ∀ j (b : InnerKeys P.q j), b.z.G = Index.splitEven 1 → Conditions P b →
    ∀ (weight : b.Weight)
      (U : Rows P.q p b.base b.z (MixedShift.replacement c.X C id rfl rfl).blocks A.names.block),
    ∃ (I : Module.End ℕ (TableIrr (B₀) →₀ ℕ)) (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I)
      (Z : MixedHead.Auxiliary.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,f₂,s₂} Hj Ω D R),
      Nonempty (∀ i, Reordering (L.ops K) P.q (D.F.standard i) (((B₀).group b.z).binaryInduced weight.χ)
        ((B₀).packet b.z).label D.V.standard) ∧
      ∀ C' : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
          (T.system.cotValue (Z.outer.amb.dual c.y.2)),
        C'.ρ = C.ρ → C'.d = C.d → C'.t = C.t → C'.m = C.m → C'.CaseC →
        Nonempty (Bottom Hj Ω C' (Z.outer.amb.dual c.y.2) I)
end
end MixedHead
open MixedHead

/-- Obtain the component comparison rows with the given normalization.
For a distinguished block of opposite type the ordinary inner calculation
uses no ambient Jacquet swap. -/
def MixedHeadComparisonStatement : Prop :=
  ComparisonLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,f₂,s₂} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {A : MixedScalar.Coordinates L c C}
    (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl))
    {T : JacquetTable (L.table K) W} {E : Type f₂} [Field E] [TopologicalSpace E]
    (Hj : TableJacquetData (L.table K) E W) (Ω : MixedTail.Scope T.spectrum) (R : c.blocks.WeilFamily)
    {Y : Type u} [Group Y] [TopologicalSpace Y]
    {ρ : ∀ b, ARep nonarchimedean Y ((L.table K).C.dim b)}
    (M : (L.table K).TensorCatalog ρ), (∃ line : W → M.T, ∀ z, M.shape (A.names.block z) = (line z.1,z.2)) →
    C.CaseC → StandardRange (L.table K) → BinaryTempered V → L.PacketInput c.key.G →
    L.ComponentTemperedInput c.key.G → PacketCoordinates.Normalized (L.ops K) P.p →
    @Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L K Λ S W _ ok c C A = R.rep →
    MixedOrders.Results.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P R →
    MixedHead.Comparisons.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,f₂,s₂} P Hj Ω R →
    ComponentComparisonRows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} A P

#check MixedHeadComparisonStatement
end Langlands.Endoscopy.CoTempered
