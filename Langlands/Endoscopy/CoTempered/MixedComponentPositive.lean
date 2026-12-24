import Langlands.Endoscopy.CoTempered.MixedComponentTopFamily
import Langlands.Endoscopy.CoTempered.MixedComponentEndpointRow
import Langlands.Endoscopy.CoTempered.MixedProjection

/-! # Positive induction above the mixed endpoint on a fixed family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet ECR MixedReplacement MixedEndpoint
open MixedTableScope MixedProjection MixedTop MixedComponentTop
open scoped Classical
universe u g r i o w t v k a l h₀
namespace MixedComponentPositive
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y z : Key K} {p : B.Presentation x} {N : p.Counts}
    {q : B.Presentation y} {H : q.Counts} {h : B.Presentation z} {L : h.Counts}
    (A : MixedAction R p N q H h L (MixedShift.replacement c.X C dual hρ hg).blocks)
    {d : Key K} (I : MixedComponentSelect.FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h₀} c C dual hρ hg
      p.residual q.residual h.residual d) (G : Index (Quadratic V))

/-- Full inductions from the stripped row up to the mark. The branching
law is used on the indicated bounded columns only. At the bottom the two
operators are those of the bounded segment before restriction. -/
structure Line where
  Y : InitialBounded.Segment I.base.scope.spectrum C.ρ C.d
  full : ℕ → Module.End ℕ (TableIrr B →₀ ℕ)
  bottom : full C.d = Y.A
  positive : I.L = cut (keep (B := B) G) Y.L
  inner : Contains (full c.X.D.b) h L
  outer : Contains (full c.X.D.b) q H
  innerGroup : Within G h.residual.G
  outerGroup : Within G q.residual.G
  branching : ∀ e, C.d ≤ e → e ≤ c.X.D.b → e % 2 = C.d % 2 →
    InitialBounded.Within I.base.scope.spectrum (full e) (Multiset.replicate 2 (C.ρ,e)) Y.weight Y.cap
  bound : ∀ e, C.d ≤ e → e ≤ c.X.D.b → e % 2 = C.d % 2 → ∀ j,
    Y.weight ((I.E.occ j).param I.T.L + Multiset.replicate 2 (C.ρ,e)) ≤ Y.cap
  pair : ∀ e, C.d < e → C.t ≤ e → e ≤ c.X.D.b → e % 2 = C.d % 2 →
    ∃ U V, PairDerivative (I.T.jac C.ρ e) (full e) U V (full (e-2))
  even : ∀ e, C.d < e → C.t ≤ e → e ≤ c.X.D.b → e % 2 = C.d % 2 →
    ∀ x y, 2 ∣ (I.T.jac C.ρ e ^ 2) (atom x) y
  commute : ∀ e, C.d < e → C.t ≤ e → e % 2 = C.d % 2 → ∀ v,
    I.T.jac C.ρ e (Y.L v) = Y.L (I.T.jac C.ρ e v)
  split : C.t = C.d → ∀ j (hmem : I.base.scope.mem (I.E.occ j)),
    Nonempty (MixedComponentEndpointRow.Data I.T I.base.scope C.ρ C.d Y ⟨I.E.occ j,hmem⟩
      ⟨(B.P q.residual).group,A.F.quotient j⟩)

end MixedComponentPositive

set_option maxHeartbeats 1800000 in
/-- Build the marked positive comparison from the segment identities on
full columns, splitting only in the coincident case. -/
def MixedComponentPositiveStatement : Prop :=
  MixedReplacementStatement.{w} → MixedComponentEndpointRowStatement.{t,v,k,i,g,r,o,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y z : Key K} {p : B.Presentation x} {N : p.Counts}
    {q : B.Presentation y} {H : q.Counts} {h : B.Presentation z} {L : h.Counts}
    (A : MixedAction R p N q H h L (MixedShift.replacement c.X C dual hρ hg).blocks)
    {d : Key K} (I : MixedComponentSelect.FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h₀} c C dual hρ hg
      p.residual q.residual h.residual d) (_sel : MixedComponentSelect.FamilySelected I)
    (G : Index (Quadratic V)) (ext : MixedTable.Fiber I.T.L z),
    C.CaseC → (∀ z ∈ c.X.φ₀, dual z.1 = z.1) →
    (∀ ξ : TableOcc B, I.base.scope.mem ξ ↔ keep G ξ.code) →
    (∀ e, Laws (keep (B := B) G) (I.T.jac C.ρ e)) →
    (∀ ψ, SeparatesAt I.base.scope.spectrum.system ψ) → I.T.Previous →
    (∀ ξ, JacquetOccurrence.Outside I.T C.ρ ξ) →
    Reads (T := I.T) I.base.scope → Agrees (T := I.T) ext A.V I.L →
    MixedComponentPositive.Line A I G → Nonempty (FamilyPositive A I)

#check MixedComponentPositiveStatement
end Langlands.Endoscopy.CoTempered
