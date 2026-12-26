import Langlands.Endoscopy.CoTempered.MixedHeadAligned

/-! # Extending the fixed mixed Jacquet diagrams -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet ECR MixedReplacement MixedEndpoint MixedPlane
open MixedTableScope MixedComponentSelectionTable MixedRealization MixedProjection
open scoped Classical
universe u g r i o w t v k a l h f s m
set_option maxHeartbeats 6400000
namespace MixedHead
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {names : MixedKeys.Names c}
    {P : MixedKeys.Pair c names (MixedShift.replacement c.X C id rfl rfl)}
    {e x z : Key K} {p : (L.table K).Presentation e}
    {T : JacquetTable (L.table K) W} {I : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    {Ω : MixedTail.Scope T.spectrum} {N : P.p.Counts} {H : P.q.Counts}
    {E : Type f} [Field E] [TopologicalSpace E] {Hj : TableJacquetData (L.table K) E W}
local notation "B₀" => L.table K

section
variable {U : Rows P.q p x z (MixedShift.replacement c.X C id rfl rfl).blocks names.block}
    (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I)

/-- Ambient Jacquet data before any projection, inner splitting or marked
summand. Only the labels of the extended remainder are used. -/
structure Outer where
  amb : JacquetAmbient c T D.swap
  inputs : ∀ laws : amb.Laws, (amb.setting laws).Inputs
  standard : ∀ j, (I (atom ⟨((B₀).P z).group,((B₀).packet z).label j⟩)).mapRange
    (Nat.cast : ℕ → ℂ) Nat.cast_zero = Finsupp.embDomain (tableFiber (B₀) ((B₀).P P.y).group)
      (D.V.character (((B₀).packet z).label j))
  label : ∀ j (b : W × ℕ+),
    (b ∈ (MixedShift.replacement c.X C id rfl rfl).blocks.base ∨ b = (c.X.block,c.X.D.factors.b)) →
    ((B₀).P z).block j = names.block (b.1,b.2,1) → T.L.label z j = (b.1,b.2.val)

end

/-- The ambient component identification at the two marked generators. -/
def Moves (Q : MixedPairing.Comparison (L.transfer K) P.y P.x) : Prop :=
  ∃ (old : {j // (B₀).C.goodType ((B₀).P P.x).group (P.p.gl j)})
    (new : {j // (B₀).C.goodType ((B₀).P P.y).group (P.q.gl j)}),
    Q.move (Packet.e (P.q.places (.inr (new,false)))) = Packet.e (P.p.places (.inr (old,false)))

section
variable {j : Fin P.q.t} (b : InnerPresentation P.q j
      ((remainder (MixedShift.replacement c.X C id rfl rfl)).map names.block))
    {U : Rows P.q p b.p.residual b.z (MixedShift.replacement c.X C id rfl rfl).blocks names.block}
    {D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I}
    (Y : Prepared D Ω) (J : Linked D N H) (O : Outer D)

/-- At the fixed result of the residual calculation, realize the enlarged
and marked rows for every compatible ambient comparison. -/
def OrdinaryExtension (Hj : TableJacquetData (B₀) E W) : Prop :=
  ∀ {Z : b.p.Counts} (inner : (L.ops K).Realizes b.p Z)
    (order : ∀ j, Reordering (L.ops K) P.q (D.F.standard j)
      ((L.ops K).ind b.p (((B₀).packet b.p.residual).toSupport j))
      (Z.label (((B₀).packet b.p.residual).label j)) (fun k => D.V.standard (Z.matchOcc ⟨j,k⟩)))
    (real : (L.ops K).Realizes P.p N) (dual : (L.ops K).Realizes P.q H)
    (finite : MixedFiniteAction (L.ops K) P.p) (td : (B₀).TemperedMembers p.residual)
    (te : (B₀).TemperedMembers e) (facts : StarMixedFacts (L.ops K) P.x),
    let R := (Y.ordinary J.J inner order).models inner dual finite td te
    let A := R.action real facts
    ((c.X.block ≠ C.ρ ∨ c.X.D.b < C.d) →
      ∀ C' : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
        (T.system.cotValue (O.amb.dual c.y.2)),
      C'.ρ = C.ρ → C'.d = C.d → C'.t = C.t → C'.m = C.m → C'.CaseC →
      Nonempty (MixedSelectionTable.Segment T Hj Ω C' (O.amb.dual c.y.2) I)) →
    (c.X.block = C.ρ → C.t ≤ c.X.D.b → Nonempty (MixedComponentTableAssembly.Line A T Ω
      c.pres.residual.G I Y.choices.fiber)) →
    ∀ (_sel : MixedComponentSelect.FamilySelected Y.result.input)
      (Q : MixedPairing.Comparison (L.transfer K) P.y P.x),
    Moves (P := P) Q → (∀ v, HEq (Q.dual v) (D.swap.dual.dual _ v)) →
    Nonempty (MixedComponentTableModel.Data A Y.result.input Q)
end

section
variable {j : Fin P.q.t} (b : InnerKeys P.q j)
    {U : Rows P.q p b.base b.z (MixedShift.replacement c.X C id rfl rfl).blocks names.block}
    {D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I}
    (Y : Prepared D Ω) (J : Linked D N H) (O : Outer D)

/-- On the split plane the enlarged calculation only uses the bottom row. -/
def PlaneExtension (Hj : TableJacquetData (B₀) E W) : Prop :=
  ∀ (weight : b.Weight)
    (order : ∀ i, Reordering (L.ops K) P.q (D.F.standard i) (((B₀).group b.z).binaryInduced weight.χ)
      ((B₀).packet b.z).label D.V.standard)
    (split : BinaryPairingStatement.{g,max g r,i,o}) (binary : BinaryTempered V) (bound : BinaryBound (B₀))
    (point : (B₀).TrivialEndpoint) (temp : L.ComponentTemperedInput c.key.G)
    (range : StandardRange (B₀)) (base : b.base.G = Index.splitEven 0)
    (hd : (B₀).C.dim (P.q.gl j) = 1)
    (good : (B₀).C.goodType ((B₀).P c.key).group (c.pres.gl c.T.j))
    (real : (L.ops K).Realizes P.q H) (norm : PacketCoordinates.Normalized (L.ops K) P.p),
    let Z := (Y.plane J.J weight order).models split binary bound point temp range base hd good real norm
    (∀ C' : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
        (T.system.cotValue (O.amb.dual c.y.2)),
      C'.ρ = C.ρ → C'.d = C.d → C'.t = C.t → C'.m = C.m → C'.CaseC →
      Nonempty (Bottom Hj Ω C' (O.amb.dual c.y.2) I)) →
    ∀ Q : MixedPairing.Comparison (L.transfer K) P.y P.x,
    (∀ v, HEq (Q.dual v) (D.swap.dual.dual _ v)) →
    Nonempty (ComponentExtension b Z Y.choices.diagrams Q Hj Ω)
end
end MixedHead
open MixedHead

/-- Extend the computed residual diagrams without changing the selection result. -/
def MixedHeadExtensionStatement : Prop :=
  MixedComponentSelectionTableStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,s} →
  MixedBoundedStatement.{t,v,k,i,g,max g r,o,w,f,s} → MixedProjectionStatement.{t,v,k,i,g,max g r,o,w,f} →
  MixedComponentPositiveStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h} → MixedReplacementStatement.{w} →
  MixedComponentEndpointRowStatement.{t,v,k,i,g,max g r,o,w} →
  JacquetAmbientStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {names : MixedKeys.Names c}
    {P : MixedKeys.Pair c names (MixedShift.replacement c.X C id rfl rfl)}
    {e : Key K} {p : (L.table K).Presentation e}
    {T : JacquetTable (L.table K) W} {I : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    {Ω : MixedTail.Scope T.spectrum} {N : P.p.Counts} {H : P.q.Counts}
    {E : Type f} [Field E] [TopologicalSpace E] (Hj : TableJacquetData (L.table K) E W)
    {j : Fin P.q.t},
   (∀ (b : InnerPresentation P.q j ((remainder (MixedShift.replacement c.X C id rfl rfl)).map names.block))
      {U : Rows P.q p b.p.residual b.z (MixedShift.replacement c.X C id rfl rfl).blocks names.block}
      {D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I}
      (Y : Prepared D Ω) (J : Linked D N H) (O : Outer D),
    C.CaseC → StandardRange (L.table K) → U.Aligned b.p →
    System.{g,max g r,i,o,w,t,v,k,f,s} T Hj Ω c.pres.residual.G → T.Previous →
    OrdinaryExtension b Y J O Hj) ∧
   ∀ (b : InnerKeys P.q j)
     {U : Rows P.q p b.base b.z (MixedShift.replacement c.X C id rfl rfl).blocks names.block}
     {D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I}
     (Y : Prepared D Ω) (J : Linked D N H) (O : Outer D), PlaneExtension b Y J O Hj

#check MixedHeadExtensionStatement
end Langlands.Endoscopy.CoTempered
