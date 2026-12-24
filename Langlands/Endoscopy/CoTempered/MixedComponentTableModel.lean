import Langlands.Endoscopy.CoTempered.MixedComponentBranchFamily
import Langlands.Endoscopy.CoTempered.MixedTableScope
import Langlands.Endoscopy.CoTempered.MixedComponentTopFamily

/-! # Realizing the table for the mixed comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet MixedReplacement MixedEndpoint
open Langlands.MoeglinWaldspurger
open scoped Classical
universe u g r i o w t v k a l h₀ f s₀ y₁ z₁
namespace MixedComponentTableModel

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
      p.residual q.residual h.residual d) (T : MixedPairing.Comparison J y x)

set_option maxHeartbeats 2400000 in
/-- Compatibility with the assigned duality, the two added generators,
and induction by the positive segment. The enlarged predecessor is only
needed away from the top comparison. -/
structure Data where
  residual : ∀ v, I.run.U ⟨(B.P p.residual).group,v⟩ =
    ⟨(B.P q.residual).group,A.J.residual v⟩
  ambient : ∀ v, I.run.U ⟨(B.P x).group,v⟩ = ⟨(B.P y).group,A.J.ambient v⟩
  duality : ∀ v, HEq (T.dual v) (I.swap.dual.dual _ v)
  amb : JacquetAmbient c I.T I.swap
  inputs : ∀ laws : amb.Laws, (amb.setting laws).Inputs
  ext : MixedTable.Fiber I.T.L z
  one : h.t = 1
  single : q.t = 1
  good : {j // B.C.goodType (B.P z).group (h.gl j)}
  old : {j // B.C.goodType (B.P x).group (p.gl j)}
  new : {j // B.C.goodType (B.P y).group (q.gl j)}
  move : T.move (e (q.places (.inr (new,false)))) = e (p.places (.inr (old,false)))
  erase : A.U.erase (e (q.places (.inr (new,false)))) = e (h.places (.inr (good,false)))
  keep : ∀ j, I.T.L.label z (h.keep j) = I.T.L.label h.residual j
  added : ∀ b, I.T.L.label z (h.places (.inr (good,b))) = (c.X.block,c.X.D.b)
  reads : MixedTableScope.Reads (T := I.T) I.base.scope
  standard₀ : MixedTableScope.Agrees (T := I.T) I.E A.F I.L
  standard : MixedTableScope.Agrees (T := I.T) ext A.V I.L
  support : ∀ (τ : TableOcc B) z, I.L (atom τ.code) z ≠ 0 → I.base.scope.mem τ
  enlarged : (c.X.block ≠ C.ρ ∨ c.X.D.b < C.d) →
    ∀ D : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
      (I.T.system.cotValue (amb.dual c.y.2)),
    D.ρ = C.ρ → D.d = C.d → D.t = C.t → D.m = C.m → D.CaseC →
    Nonempty (MixedTail.FamilyData.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r}
      I.T.spectrum D (amb.dual c.y.2) I.L)
  positive : c.X.block = C.ρ → C.t ≤ c.X.D.b → Nonempty (MixedComponentTop.FamilyPositive A I)

end MixedComponentTableModel

set_option maxHeartbeats 2400000 in
/-- Construct the two standard supports and the marked top comparison
at the actual summand selected on the smaller packet. -/
def MixedComponentTableModelStatement : Prop :=
  MixedComponentTopFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h₀,f} → MixedReplacementStatement.{w} →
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
      p.residual q.residual h.residual d) (T : MixedPairing.Comparison J y x)
    (sel : MixedComponentSelect.FamilySelected I) {X : StarData.{u,g,r,i,o}} {U : StarKeyData X B p}
    {s : N.Summand ((B.packet p.residual).label sel.occ)} (mark : StarMarked R S U N ⟨sel.occ,s⟩)
    (M : MixedMember.Input.{u,g,r,i,o,w,t,v,k,a,l,s₀,y₁,z₁} c C p N sel.occ),
    C.CaseC → (∀ z ∈ c.X.φ₀, dual z.1 = z.1) → X.factors = M.factors →
    mark.ρ = c.mark.ρ → A.F = I.F →
    ∀ {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} {P : F.TopologicalData},
    JacquetNegative.{u,g,r,i,o,w,t,v,k,a,l,h₀,u,f} (T := I.T) I.swap F P →
    (∀ (G : B.C.G) (π : B.S.Irr G) (m : HalfMultisegment Λ) (G' : LocalGroup.{g})
      (τ : G'.Irr.{g,r}), S.IsStandardModule (H := B.Y.group G) π m τ →
        S.Embeds (H := B.Y.group G) π m τ) →
    MixedComponentTableModel.Data A I T →
    Nonempty (MixedComponentBranch.FamilyTable.{u,g,r,i,o,w,t,v,k,a,l,h₀,f} A I T ⟨sel.occ,s⟩)

#check MixedComponentTableModelStatement
end Langlands.Endoscopy.CoTempered
