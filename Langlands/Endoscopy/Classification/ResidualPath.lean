import Langlands.Endoscopy.Classification.CharacterLevels
import Langlands.Endoscopy.Classification.WordPartners

/-! # Determinant actions along a chain of residual packets -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Presentation Packet Transfers.Operators
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,max g r,o} K) (chart : ∀ y : Key K, B.Presentation y → Prop)

/-- At each nonterminal key choose one proper presentation. Positive degree
at the end requires only the finite character check. -/
inductive ResidualPath : Key K → Prop where
  | zero {x : Key K} (h : x.G.degree = 0) : ResidualPath x
  | table {x : Key K} (hp : 0 < x.G.degree) (reg : (B.group x).haar.Regular)
      (C : B.CharacterLevel x) (test : C.Orthogonal) : ResidualPath x
  | step {x : Key K} (reg : (B.group x).haar.Regular) (p : B.Presentation x) (ht : 0 < p.t)
      (geom : chart x p) (tail : ResidualPath p.residual) : ResidualPath x

namespace ResidualPath
variable {B chart} {x : Key K}

/-- The set on which charts are supplied need only contain the chosen
successor when there is no direct character calculation. -/
theorem of_steps {S : Set (Key K)} (hx : x ∈ S)
    (steps : ∀ y ∈ S, 0 < y.G.degree → (B.group y).haar.Regular ∧
      ((∃ C : B.CharacterLevel y, C.Orthogonal) ∨
       ∃ p : B.Presentation y, 0 < p.t ∧ chart y p ∧ p.residual ∈ S)) : B.ResidualPath chart x := by
  induction x using (measure (fun y : Key K => y.G.degree)).wf.induction with
  | h x ih =>
    rcases Nat.eq_zero_or_pos x.G.degree with h0 | hp
    · exact .zero h0
    obtain ⟨reg, ⟨C,test⟩ | ⟨p,ht,c,mem⟩⟩ := steps x hx hp
    · exact .table hp reg C test
    exact .step reg p ht c (ih _ (p.proper ht).smaller mem)

variable {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}

/-- Propagate the action up one proper presentation, with no condition on
any other parabolic or any other residual key. -/
theorem lift {p : B.Presentation x} (ht : 0 < p.t) (reg : (B.group x).haar.Regular)
    (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (ha : R.ALIR x) (hs : R.Scalar x) (hf : (B.packet x).ConstantOnFibers)
    (cmp : B.C.kind (B.P x).group = .evenO → R.ClassReflection p)
    (act : B.EvenAction p.residual) : B.EvenAction x := by
  have hp : 0 < x.G.degree := lt_of_le_of_lt (Nat.zero_le _) (p.proper ht).smaller
  apply (evenAction_iff_generators_of_constant hf hp (fun _ => reg) hd).mpr
  intro he
  obtain ⟨χ,hz,hχ,pairs⟩ := (cmp he).signedPairs ht he (central_det_evenO hd he) act.hasDetAction
  exact (R.generatorTests_iff p ha).mp (pairs.generatorTests hs hχ)

theorem evenAction {G : Index (Quadratic W)} (path : B.ResidualPath chart x)
    (ep : B.TrivialEndpoint) (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (lower : ∀ y : Key K, y.G.Smaller G → R.ALIR y ∧ R.Scalar y ∧ (B.packet y).ConstantOnFibers)
    (cmp : ∀ y : Key K, y.G.Smaller G → ∀ p : B.Presentation y, 0 < p.t → chart y p →
      B.C.kind (B.P y).group = .evenO → R.ClassReflection p)
    (lt : x.G.Smaller G) : B.EvenAction x := by
  induction path with
  | zero h => exact evenAction_of_degree_zero ep h
  | table hp reg C test =>
    exact (C.evenAction_iff (lower _ lt).2.2 hp (fun _ => reg) hd).mpr fun _ => test
  | step reg p ht geom _ ih =>
    obtain ⟨ha,hs,hf⟩ := lower _ lt
    exact lift ht reg hd ha hs hf (cmp _ lt p ht geom) (ih (Nat.lt_trans (p.proper ht).smaller lt))

end ResidualPath
end Langlands.Endoscopy.Classification.PacketTable
