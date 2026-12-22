import Langlands.Endoscopy.CoTempered.MixedBranch
import Langlands.Endoscopy.CoTempered.JacquetChains

/-! # Comparison at and above the top length of the mixed chain -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet MixedReplacement MixedEndpoint
open Langlands.MoeglinWaldspurger
open scoped Classical
universe u g r i o w t v k a l h₀ f
namespace MixedTop

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y z : Key K} {p : B.Presentation x} {N : p.Counts}
    {q : B.Presentation y} {H : q.Counts} {h : B.Presentation z} {L : h.Counts}

/-- The operator on the table contains the summands of each realized induction. -/
def Contains (G : Module.End ℕ (TableIrr B →₀ ℕ)) (p : B.Presentation x) (N : p.Counts) : Prop :=
  ∀ (u : p.Class) (j : N.Summand u.val),
    G (atom ⟨(B.P p.residual).group,u.val⟩) ⟨(B.P x).group,N.label u.val j⟩ ≠ 0

variable (A : MixedAction R p N q H h L (MixedShift.replacement c.X C dual hρ hg).blocks)
    {d : Key K} (I : MixedSelect.Input.{u,g,r,i,o,w,t,v,k,a,l,h₀} c C dual hρ hg
      p.residual q.residual h.residual d)

/-- Induction and derivative comparisons for the positive segment. The same
operator `G` realizes both one-block inductions at the marked length. -/
structure Positive where
  G : ℕ → Module.End ℕ (TableIrr B →₀ ℕ)
  Q : ℕ → Module.End ℕ (TableIrr B →₀ ℕ)
  inner : Contains (G c.X.D.b) h L
  outer : Contains (G c.X.D.b) q H
  standard : ∀ j (v : B.S.Irr (B.P y).group), (A.V.standard j).factors v.val ≠ 0 →
    I.L (atom ⟨(B.P z).group,(B.packet z).label j⟩) ⟨(B.P y).group,v⟩ ≠ 0
  param : ∀ e, C.d ≤ e → e ≤ c.X.D.b → e % 2 = C.d % 2 → ∀ (j : (B.packet h.residual).Occ)
    (π : TableOcc B), G e (atom (I.E.occ j).code) π.code ≠ 0 →
    π.param I.T.L = (I.E.occ j).param I.T.L + Multiset.replicate 2 (C.ρ,e)
  pair : ∀ e, C.d < e → C.t ≤ e → e ≤ c.X.D.b → e % 2 = C.d % 2 →
    ∃ U V, ECR.PairDerivative (I.T.jac C.ρ e) (G e) U V (G (e-2))
  divided : ∀ e, C.d < e → C.t ≤ e → e ≤ c.X.D.b → e % 2 = C.d % 2 → ∀ v,
    (I.T.jac C.ρ e ^ 2) v = 2 • Q e v
  commute : ∀ e, C.d < e → C.t ≤ e → e % 2 = C.d % 2 → ∀ v,
    I.T.jac C.ρ e (I.L v) = I.L (I.T.jac C.ρ e v)
  endpoint : C.t = C.d → ∀ j, ∃ R' B' temp v,
    Nonempty (MixedEndpoint.Row (I.T.jac C.ρ C.d) (G C.d) I.L R' B' temp (I.E.occ j).code
      ⟨(B.P q.residual).group,A.F.quotient j⟩ v)

end MixedTop

set_option maxHeartbeats 1600000 in
/-- Extract the two HNT strings at the smaller mark and construct the top
comparison in the same Jacquet table. -/
def MixedTopStatement : Prop :=
  MixedReplacementStatement.{w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y z : Key K} {p : B.Presentation x} {N : p.Counts}
    {q : B.Presentation y} {H : q.Counts} {h : B.Presentation z} {L : h.Counts}
    (A : MixedAction R p N q H h L (MixedShift.replacement c.X C dual hρ hg).blocks)
    {d : Key K} (I : MixedSelect.Input.{u,g,r,i,o,w,t,v,k,a,l,h₀} c C dual hρ hg
      p.residual q.residual h.residual d) (ext : MixedTable.Fiber I.T.L z)
    (sel : MixedSelect.Selected I) {X : StarData.{u,g,r,i,o}} {U : StarKeyData X B p}
    {s : N.Summand ((B.packet p.residual).label sel.occ)} (mark : StarMarked R S U N ⟨sel.occ,s⟩),
    C.CaseC → (∀ z ∈ c.X.φ₀, dual z.1 = z.1) → X.factors.a = c.X.D.factors.a →
    X.factors.b = c.X.D.factors.b → mark.ρ = c.mark.ρ → A.F = I.F →
    (∀ v, I.P.dual (A.J.residual v) = v) →
    (∀ v, I.run.U.symm ⟨(B.P y).group,A.J.ambient v⟩ = ⟨(B.P x).group,v⟩) →
    c.X.block = C.ρ → C.t ≤ c.X.D.b →
    ∀ {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} {P : F.TopologicalData},
    JacquetNegative.{u,g,r,i,o,w,t,v,k,a,l,h₀,u,f} (T := I.T) I.swap F P →
    (∀ (G : B.C.G) (π : B.S.Irr G) (m : HalfMultisegment Λ) (G' : LocalGroup.{g})
      (τ : G'.Irr.{g,r}), S.IsStandardModule (H := B.Y.group G) π m τ →
        S.Embeds (H := B.Y.group G) π m τ) →
    MixedTop.Positive A I → ∀ a : L.Occ,
    A.J.residual ((B.packet p.residual).label sel.occ) = A.F.quotient a.1 →
    A.J.ambient ((B.packet x).label (N.matchOcc ⟨sel.occ,s⟩)) = A.V.quotient (L.matchOcc a) →
    MixedLabel.AtTop.{u,w,max o t,max (r+1) g v,i,o,max g (r+1),f}
      I.T.spectrum C.ρ c.X.D.b C.d C.t I.L (I.E.occ a.1) (ext.occ (L.matchOcc a))
      ⟨(B.P q.residual).group,A.F.quotient a.1⟩ ⟨(B.P y).group,A.V.quotient (L.matchOcc a)⟩

#check MixedTopStatement
end Langlands.Endoscopy.CoTempered
