import Langlands.Endoscopy.Classification.GeneralStep
import Langlands.Endoscopy.Classification.LocalAubertReference
import Langlands.Endoscopy.Classification.LocalIndependenceProof

/-! # Determinant twists in the residual induction formula -/

noncomputable section
namespace Langlands.Endoscopy
open scoped Classical
universe u v w i g r o a l

namespace ECR.Parabolic.Induction
open Packet
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P Q : Parameter.{u,v,w,i} C} {B : Multiset C.Block}
    {T : GeneralLinearData.{u,v,w,l} C B}
    {I : S.Irr P.group → S.Irr Q.group →₀ ℂ} (J : Induction T S P Q I)

/-- Each residual term of a test on one component stays on that component. -/
theorem rest_onComponent {f : S.Test Q.group} {d : ZMod 2}
    (hf : S.OnComponent d f) (j : Fin (J.ct f).n) :
    S.OnComponent d ((J.ct f).rest j) := by
  intro x hx
  apply J.component f j x
  intro y hy
  apply hf
  simpa only [Spectrum.component, hy] using hx

include J in
/-- Character induction commutes with determinant twist. This uses the
component condition on the constant term for every test of the full group. -/
theorem det_commutes (s : S.DetTwist P.group) (t : S.DetTwist Q.group)
    (tests : S.ComponentTests Q.group) (indep : LinearIndependent ℂ (S.theta Q.group)) :
    s.Commutes t I := by
  intro π
  apply S.realize_injective indep
  funext f
  have part {d : ZMod 2} {h : S.Test Q.group} (hh : S.OnComponent d h) :
      S.realize Q.group (I (s.twist π)) h =
        S.realize Q.group ((I π).mapDomain t.twist) h := by
    rw [t.realize_twist _ hh, J.trace, J.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [s.trace π d _ (J.rest_onComponent hh j), mul_left_comm]
  obtain ⟨f₀,f₁,h₀,h₁,add⟩ := tests.split 0 f
  rw [S.realize_add_test add, S.realize_add_test add, part h₀, part h₁]

end ECR.Parabolic.Induction

namespace Classification.PacketTable
open ECR.Parabolic
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- The part of the determinant action used by residual induction. -/
def HasDetAction (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) : Prop :=
  B.C.kind (B.P x).group = .evenO →
    ∃ d : B.S.DetTwist (B.P x).group, Nonempty (B.Action x d)

theorem EvenAction.hasDetAction (h : B.EvenAction x) : B.HasDetAction x := by
  intro he
  obtain ⟨_,d,_,_,ha⟩ := h he
  exact ⟨d,ha⟩

namespace ProperInduction
variable (p : B.ProperInduction x)

theorem residual_kind : B.C.kind (B.P p.residual).group = B.C.kind (B.P x).group := by
  rw [B.kind, B.kind, B.group_eq, B.group_eq]
  suffices ∀ G H : Index (Quadratic W), G.SameFamily H → H.kind = G.kind from
    this _ _ p.same
  intro G H h
  cases G <;> cases H <;> simp_all only [Index.SameFamily, Index.kind]

/-- The comparison for the induction matrix follows from the two packet
actions, without any separate choice of permutations of induced summands. -/
theorem twists_of_actions {A : GeneralLinearData.{u,v,w,l} B.C p.glBlocks}
    {I : p.MatrixOfClasses} (J : Induction A B.S (B.P p.residual) (B.P x) I)
    (small : B.HasDetAction p.residual) (large : B.HasDetAction x) :
    p.Twists I := by
  intro hx
  obtain ⟨s,⟨hs⟩⟩ := small (p.residual_kind.trans hx)
  obtain ⟨t,⟨ht⟩⟩ := large hx
  have tests := B.splitComponentTests x
  exact ⟨⟨tests,s,t,hs,ht,J.det_commutes s t tests (localIndependence.2 B x)⟩⟩

end ProperInduction

namespace Transfers.Operators
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} (R : D.Operators)

/-- Nonselfdual one-pair input on the actual table, with packet actions
in place of a condition on the full induction matrix. -/
def ResidualTransfer (x : Key K) : Prop :=
  ∀ (p : B.ProperInduction x), p.t = 1 →
    ¬ (∀ j, B.C.dualConj (p.gl j) = p.gl j) →
    B.HasDetAction p.residual ∧ B.HasDetAction x ∧
    ∃ (P : ParabolicModel (B.group x).X (p.Levi R.linear))
      (A : GeneralLinearData.{u,v,w,l} B.C p.glBlocks) (I : p.MatrixOfClasses)
      (J : Induction A B.S (B.P p.residual) (B.P x) I),
      P.Normalized (B.group x) ∧ Nonempty (p.Unmarked R.linear P I) ∧ p.TransferTests D J

theorem residualInput_of_transfer (removal : B.PairRemoval x)
    (normalized : ∀ (p : B.Presentation x), p.t = 1 → (R.model p).Normalized (B.group x))
    (transfer : R.ResidualTransfer.{u,v,w,i,g,r,o,a,l} x) :
    R.ResidualInput.{u,v,w,i,g,r,o,a,l} x := by
  refine ⟨removal,normalized,?_⟩
  intro p hp hn
  obtain ⟨hs,ht,P,A,I,J,hP,hu,hJ⟩ := transfer p hp hn
  exact ⟨P,A,I,J,hP,hu,hJ,p.twists_of_actions J hs ht⟩

end Transfers.Operators
end Classification.PacketTable
end Langlands.Endoscopy
