import Langlands.Endoscopy.Classification.LocalAubertLinkedTwists
import Langlands.Endoscopy.Classification.PrincipalOrbitTwist

/-! Principal links from determinant twists of measured orbital rows. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet PrincipalCuts SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
universe u v w i g r o a l t
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {s : A (B.P x).I}
    {D T : B.Transfers.{u,v,w,i,g,r,o,a}} {M : Multiset B.C.Block}

namespace Side
variable (p q : B.Side x M)

/-- From the changed factor `p` to the original factor `q`. The ratio of
characters is applied to the determinant on the first GL group. -/
structure TwistRows (D : B.Transfers.{u,v,w,i,g,r,o,a}) where
  transport : (D.gl p.key).TwistTransport.{u,v,w,i,g,r,o,a,l} (D.gl q.key)
    (q.factor.eta * p.factor.eta⁻¹) (B.P p.key).blocks
  source : D.PrincipalRows p.key
  target : D.PrincipalRows q.key
  first : D.PresentsRows p.key source
  second : D.PresentsRows q.key target
  partner : source → target
  ratio : source → ℂˣ
  orbits : ∀ R : source, transport.RowTwist R.val (partner R).val (ratio R)

namespace TwistRows
variable {p q} (Y : p.TwistRows.{u,v,w,i,g,r,o,a,l} q D)
    (h : B.S.ConnectedTest p.factor.param.group) (k : B.S.ConnectedTest q.factor.param.group)

/-- Comparison of the stable orbital sums after the change of twist. -/
def Stable : Prop :=
  ∀ R : Y.source,
    R.val.stableForm (restrict (B.group p.key) (p.atKey rfl h).val) = (Y.ratio R : ℂ) *
      (Y.partner R).val.stableForm (restrict (B.group q.key) (q.atKey rfl k).val)

theorem send_matches (stable : Y.Stable h k) (f : SchwartzBruhat (D.gl q.key).glGroup.X)
    (hf : (D.L q.key).matching (D.L q.key).principal f (q.atKey rfl k)) :
    (D.L p.key).matching (D.L p.key).principal (Y.transport.send f) (p.atKey rfl h) := by
  apply (Y.first _ _).mpr
  intro R hR
  let r : Y.source := ⟨R,hR⟩
  have hm := (Y.second _ _).mp hf _ (Y.partner r).property
  apply (R.matches_iff _ _).mpr
  exact ((Y.orbits r).glForm f).trans ((congrArg ((Y.ratio r : ℂ) * ·)
    (((Y.partner r).val.matches_iff _ _).mp hm)).trans (stable r).symm)

/-- One original principal preimage suffices. Its determinant-weighted
pullback is a preimage on the changed side with equal extended trace. -/
theorem link (stable : Y.Stable h k) (hi : q.PrincipalImage D k) :
    p.PrincipalLink D q h k := by
  obtain ⟨f,hf⟩ := hi
  exact ⟨Y.transport.send f,f,Y.send_matches h k stable f hf,hf,(Y.transport.character_eq f).symm⟩

end TwistRows
end Side

namespace Orbital.Atlas
variable {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k]
    (A : Atlas k T) {q : B.Choice T.transfer x s} (C : Charts k T q)

/-- Compare each changed normalized match with one original match at the
same full test. The GL transport for each side is fixed for all tests. -/
structure TwistComparison where
  original : Charts k T (T.choice x s)
  installed : original.atlas = A
  pos : q.pos.TwistRows.{u,v,w,i,g,r,o,a,l} (T.choice x s).pos A.table
  neg : q.neg.TwistRows.{u,v,w,i,g,r,o,a,l} (T.choice x s).neg A.table
  compare : ∀ f, B.S.Support (B.P x) s f → ∀ h, C.ordMatch f h →
    ∃ p, original.ordMatch f p ∧
      (T.choice x s).pos.PrincipalImage A.table p.1 ∧
      (T.choice x s).neg.PrincipalImage A.table p.2 ∧
      pos.Stable h.1 p.1 ∧ neg.Stable h.2 p.2

variable {A C} (Y : A.TwistComparison.{u,v,w,i,g,r,o,a,l,t} C)

include Y in
theorem TwistComparison.linked : A.Linked C := by
  refine ⟨Y.original,Y.installed,?_⟩
  intro f hf h hm
  obtain ⟨p,hp,ip,in',sp,sn⟩ := Y.compare f hf h hm
  exact ⟨p,hp,Y.pos.link _ _ sp ip,Y.neg.link _ _ sn in'⟩

include Y in
theorem TwistComparison.ordered {n : ℕ} (ep : B.TrivialEndpoint) (hp : ∀ y, B.Presents y)
    (ht : A.table.row.TemperedThrough n) (le : x.G.degree ≤ n) (temp : x.G.Tempered x.ψ) :
    C.OrderedIdentity :=
  A.ordered_of_linked ep hp ht le temp C Y.linked

end Orbital.Atlas
end Langlands.Endoscopy.Classification.PacketTable
