import Langlands.Endoscopy.Classification.DescentScalar

/-! # Determining a mixed packet from a single choice of induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.Transfers.Operators
open Presentation
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators} {x : Key K}
    {F : A (B.P x).I → B.S.Test (B.P x).group → ℂ}

theorem MixedTests.descend (h : R.MixedTests x F) (hg : (R.model (whole B x)).IsIdentity) :
    R.DescentTests x := ⟨hg,h.operatorTests⟩

/-- Isolation need only give the coefficients. The comparisons force assignment. -/
theorem MixedTests.isolated {Z : B.Provisional x} (h : R.MixedTests x Z.normalized)
    (hg : (R.model (whole B x)).IsIdentity) (E : Z.Isolation) : E.Assigned ∧ R.IsolatedRow x := by
  have ha : E.Assigned := h.matches (h.descend hg).model E.packet E.distribution
  exact ⟨ha,Z,E,ha,h⟩

/-- All simultaneous markings give the same packet, including its multiplicities. -/
theorem MixedTests.induced {p : B.ProperInduction x}
    {P : ParabolicModel (B.group x).X (p.Levi R.linear)}
    {M : B.ComponentAction x p.residual p.keep (p.ind R.linear P)} (h : R.MixedTests x M.value)
    (hg : (R.model (whole B x)).IsIdentity) (hn : P.Normalized (B.group x)) : R.InducedRow p :=
  ⟨P,M,hn,h,fun d => h.matches (h.descend hg).model d.packet d.distribution⟩

/-- One positive presentation with normalized operators or one proper induction
with a component action suffices outside the distinct good case. -/
structure SelectedMixed (R : D.Operators) (x : Key K) : Prop where
  geometry : (R.model (whole B x)).IsIdentity
  isolated : B.DistinctGood x → R.OperatorTests x
  proper : ¬ B.DistinctGood x →
    (R.OperatorTests x ∧ ∃ p : B.Presentation x, 0 < p.t ∧ (R.model p).Normalized (B.group x)) ∨
    ∃ (p : B.ProperInduction x) (P : ParabolicModel (B.group x).X (p.Levi R.linear))
      (M : B.ComponentAction x p.residual p.keep (p.ind R.linear P)),
        P.Normalized (B.group x) ∧ R.MixedTests x M.value

open private InducedRow.value_eq from Langlands.Endoscopy.Classification.GeneralStepProof

theorem SelectedMixed.consequences (h : R.SelectedMixed x) :
    R.DescentTests x ∧ (¬ B.DistinctGood x → R.NormalizedInduction x) := by
  by_cases hd : B.DistinctGood x
  · exact ⟨⟨h.geometry,h.isolated hd⟩,fun hn => (hn hd).elim⟩
  rcases h.proper hd with ⟨t,p,hp,hn⟩ | ⟨p,P,M,hn,t⟩
  · have tests : R.DescentTests x := ⟨h.geometry,t⟩
    have compat := tests.relations.2.2.1.1
    exact ⟨tests,fun _ => ⟨p.proper hp,R.model p,hn,proper_decomposition compat p hp⟩⟩
  have row : R.InducedRow p := MixedTests.induced (M := M) t h.geometry hn
  exact ⟨t.descend h.geometry,fun _ => (InducedRow.value_eq row).1⟩

end PacketTable.Transfers.Operators

namespace LocalSystem
variable {L : LocalSystem.{u,v,w,i,g,r,o,a} W} {G : Index (Quadratic W)} {ψ : G.Param}

theorem selected_relations (h : (L.ops G.extension).SelectedMixed (G.key ψ)) :
    L.Relations G ψ ∧ (L.table G.extension).EvenAction (G.key ψ) ∧
      ((L.table G.extension).packet (G.key ψ)).ConstantOnFibers ∧ (L.ops G.extension).Scalar (G.key ψ) ∧
      (¬ (L.table G.extension).DistinctGood (G.key ψ) → (L.ops G.extension).NormalizedInduction (G.key ψ)) := by
  obtain ⟨tests,ind⟩ := h.consequences
  obtain ⟨h₁,h₂,ha,he,hc,hs⟩ := tests.relations
  let B := L.table G.extension
  let x := G.key ψ
  have hp : B.Paired x := ⟨L.presents _ x,fun j s =>
    PacketTable.character_sign (B := B) (P := B.P x) ((B.packet x).pairing j) s⟩
  exact ⟨⟨⟨hp,h₁,h₂⟩,ha⟩,he,hc,hs,ind⟩

end LocalSystem
end Langlands.Endoscopy.Classification
