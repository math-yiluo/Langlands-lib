import Langlands.Endoscopy.CoTempered.MixedComponentSelectionTable
import Langlands.Endoscopy.CoTempered.MixedComponentPositive
import Langlands.Endoscopy.CoTempered.MixedComponentTableModel

/-! # The two standard characters on the mixed Jacquet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet ECR MixedReplacement MixedEndpoint
open MixedTableScope MixedProjection MixedTop MixedComponentTop
open scoped Classical
universe u g r i o w t v k a l h₀ f s₀
namespace MixedComponentTableAssembly
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y z : Key K} {p : B.Presentation x} {N : p.Counts}
    {q : B.Presentation y} {H : q.Counts} {h : B.Presentation z} {L : h.Counts}
    (A : MixedAction R p N q H h L (MixedShift.replacement c.X C dual hρ hg).blocks)
    (T : JacquetTable B W) (Ω : MixedTail.Scope T.spectrum) (G : Index (Quadratic V))
    (I : Module.End ℕ (TableIrr B →₀ ℕ)) (b₀ : MixedTable.Fiber T.L h.residual)

/-- Marked segment data before projection and before a choice of tail. -/
structure Line where
  Y : InitialBounded.Segment Ω.spectrum C.ρ C.d
  full : ℕ → Module.End ℕ (TableIrr B →₀ ℕ)
  bottom : full C.d = Y.A
  positive : I = Y.L
  inner : Contains (full c.X.D.b) h L
  outer : Contains (full c.X.D.b) q H
  outerGroup : Within G q.residual.G
  branching : ∀ e, C.d ≤ e → e ≤ c.X.D.b → e % 2 = C.d % 2 →
    InitialBounded.Within Ω.spectrum (full e) (Multiset.replicate 2 (C.ρ,e)) Y.weight Y.cap
  bound : ∀ e, C.d ≤ e → e ≤ c.X.D.b → e % 2 = C.d % 2 → ∀ j,
    Y.weight ((b₀.occ j).param T.L + Multiset.replicate 2 (C.ρ,e)) ≤ Y.cap
  pair : ∀ e, C.d < e → C.t ≤ e → e ≤ c.X.D.b → e % 2 = C.d % 2 →
    ∃ U V, PairDerivative (T.jac C.ρ e) (full e) U V (full (e-2))
  even : ∀ e, C.d < e → C.t ≤ e → e ≤ c.X.D.b → e % 2 = C.d % 2 →
    ∀ x y, 2 ∣ (T.jac C.ρ e ^ 2) (atom x) y
  commute : ∀ e, C.d < e → C.t ≤ e → e % 2 = C.d % 2 → ∀ v,
    T.jac C.ρ e (Y.L v) = Y.L (T.jac C.ρ e v)
  split : C.t = C.d → ∀ j (hmem : Ω.mem (b₀.occ j)),
    Nonempty (MixedComponentEndpointRow.Data T Ω C.ρ C.d Y ⟨b₀.occ j,hmem⟩
      ⟨(B.P q.residual).group,A.F.quotient j⟩)

variable {E : Type f} [Field E] [TopologicalSpace E] (Hj : TableJacquetData B E W)
    {T Ω G I} {d : Key K}
    (D : MixedComponentSelectionTable.Diagrams.{u,g,r,i,o,w,t,v,k,a,l,h₀} T G c C dual hρ hg
      p.residual q.residual h.residual d I) (P : MixedPairing.Comparison J y x)

set_option maxHeartbeats 2400000 in
/-- Data on the presentations and the two ambient packets. The duality
relations here are on individual groups. -/
structure Rows (Ω : MixedTail.Scope T.spectrum) where
  residual : ∀ v, D.P.dual (A.J.residual v) = v
  ambient : ∀ v, P.dual (A.J.ambient v) = v
  same : y.G = x.G
  duality : ∀ v, HEq (P.dual v) (D.swap.dual.dual _ v)
  amb : JacquetAmbient c T D.swap
  inputs : ∀ laws : amb.Laws, (amb.setting laws).Inputs
  ext : MixedTable.Fiber T.L z
  one : h.t = 1
  single : q.t = 1
  good : {j // B.C.goodType (B.P z).group (h.gl j)}
  old : {j // B.C.goodType (B.P x).group (p.gl j)}
  new : {j // B.C.goodType (B.P y).group (q.gl j)}
  move : P.move (e (q.places (.inr (new,false)))) = e (p.places (.inr (old,false)))
  erase : A.U.erase (e (q.places (.inr (new,false)))) = e (h.places (.inr (good,false)))
  keep : ∀ j, T.L.label z (h.keep j) = T.L.label h.residual j
  added : ∀ b, T.L.label z (h.places (.inr (good,b))) = (c.X.block,c.X.D.b)
  standard : Agrees (T := T) ext A.V I
  enlarged : (c.X.block ≠ C.ρ ∨ c.X.D.b < C.d) →
    ∀ D : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
      (T.system.cotValue (amb.dual c.y.2)),
    D.ρ = C.ρ → D.d = C.d → D.t = C.t → D.m = C.m → D.CaseC →
    Nonempty (MixedSelectionTable.Segment T Hj Ω D (amb.dual c.y.2) I)
  positive : c.X.block = C.ρ → C.t ≤ c.X.D.b → Nonempty (Line A T Ω G I D.fiber)

end MixedComponentTableAssembly

set_option maxHeartbeats 4200000 in
/-- Fiberwise surjectivity and construction of the table on the enlarged
and marked sources, from raw representation comparisons. -/
def MixedComponentTableAssemblyStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K},
    (∀ (Jd : B.Duality) (U : Equiv.Perm (TableIrr B)), JacquetHead.Action Jd U →
      ∀ M, Function.Surjective (Jd.dual M)) ∧
    (MixedComponentSelectionTableStatement.{u,g,r,i,o,w,t,v,k,a,l,h₀,f,s₀} →
  MixedComponentPositiveStatement.{u,g,r,i,o,w,t,v,k,a,l,h₀} → MixedReplacementStatement.{w} →
  MixedComponentEndpointRowStatement.{t,v,k,i,g,r,o,w} → JacquetAmbientStatement.{u,g,r,i,o,w,t,v,k,a,l,h₀} →
    MixedBoundedStatement.{t,v,k,i,g,r,o,w,f,s₀} → MixedProjectionStatement.{t,v,k,i,g,r,o,w,f} →
    ∀ {W : Type w} [DecidableEq W] {E : Type f} [Field E] [TopologicalSpace E]
      (T : JacquetTable B W) (Hj : TableJacquetData B E W) (Ω : MixedTail.Scope T.spectrum)
      (G : Index (Quadratic V)) (I : Module.End ℕ (TableIrr B →₀ ℕ)),
    MixedComponentSelectionTable.System.{g,r,i,o,w,t,v,k,f,s₀} T Hj Ω G → T.Previous →
    ∀ {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
      {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
      {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
      {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
      {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
      {x y z : Key K} {p : B.Presentation x} {N : p.Counts}
      {q : B.Presentation y} {H : q.Counts} {h : B.Presentation z} {L : h.Counts}
      (A : MixedAction R p N q H h L (MixedShift.replacement c.X C dual hρ hg).blocks)
      {d : Key K} (D : MixedComponentSelectionTable.Diagrams.{u,g,r,i,o,w,t,v,k,a,l,h₀} T G c C dual hρ hg
        p.residual q.residual h.residual d I) (P : MixedPairing.Comparison J y x),
      C.CaseC → (∀ z ∈ c.X.φ₀, dual z.1 = z.1) → A.F = D.F →
      MixedSelectionTable.Segment T Hj Ω C D.swap.occ I →
      MixedComponentTableAssembly.Rows A Hj D P Ω →
      ∃ Z : MixedComponentSelectionTable.Result Ω D, ∀ _sel : MixedComponentSelect.FamilySelected Z.input,
        Nonempty (MixedComponentTableModel.Data A Z.input P))

#check MixedComponentTableAssemblyStatement
end Langlands.Endoscopy.CoTempered
