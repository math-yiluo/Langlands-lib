import Langlands.Endoscopy.Classification.WordLaws
import Langlands.Endoscopy.Classification.SelectedDegree

/-! # Packet relations from word comparisons without a choice of proper induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
universe u v w i g r o a l e₀ j₀ z₀ b₀
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.Transfers.Operators
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,max g r,o} K}
    {x : Key K} {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}
    {F : A (B.P x).I → B.S.Test (B.P x).group → ℂ}

/-- Comparisons in which product tests are required only at positive length. -/
structure WordTests (R : D.Operators) (x : Key K)
    (F : A (B.P x).I → B.S.Test (B.P x).group → ℂ) : Prop extends R.WordComparisons x F where
  principal : ∀ f h, (D.L x).matching (D.L x).principal f h →
    (D.L x).extendedTheta f = F 0 h.val
  empty : R.EmptyGeometry x
  unit : ∀ (p : B.Presentation x) c, R.NormalizedUnit p c
  extension : ∀ p : B.Presentation x, p.t = 0 → R.ResidualExtension p
  positive : ∀ p : B.Presentation x, 0 < p.t → (R.model p).Normalized (B.group x) ∧ R.ProductTests p
  even : B.C.kind (B.P x).group = .evenO →
    0 < x.G.degree ∧ (B.group x).haar.Regular ∧
    ∀ (p : B.Presentation x) (z : p.Word) f,
      B.S.OnComponent ((B.P x).family.det (p.component z) + 1) f → R.value p z f = 0

theorem WordTests.normalized (T : R.WordTests x F)
    (res : ∀ y : Key K, y.G.Smaller x.G → D.ECR2 y ∧ (B.packet y).ConstantOnFibers) :
    R.NormalizedTests x F := by
  refine ⟨T.toWordComparisons,T.empty,fun p ht => (T.positive p ht).1,T.principal,?_,T.even⟩
  intro p
  rcases Nat.eq_zero_or_pos p.t with he | ht
  · exact (T.extension p he).empty he (T.unit p)
  obtain ⟨he,hf⟩ := res p.residual (p.proper ht).smaller
  exact (T.positive p ht).2.laws (T.unit p) he hf

end PacketTable.Transfers.Operators

namespace LocalSystem
section Packet
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W))

/-- The local packet conclusions, with unitarity in the mixed range whenever
there is a positive presentation by self-dual blocks. -/
structure WordPacket (ψ : G.Param) : Prop where
  point : L.PointRelations G ψ
  relations : L.row.Relations G ψ
  constant : ((L.table G.extension).packet (G.key ψ)).ConstantOnFibers
  scalar : (L.ops G.extension).Scalar (G.key ψ)
  tempered : G.Tempered ψ → (L.table G.extension).UnitaryMembers (G.key ψ)
  mixed : ¬ G.Tempered ψ → ¬ G.CoTempered ψ →
    (∃ q : (L.table G.extension).Presentation (G.key ψ), 0 < q.t) →
      (L.table G.extension).UnitaryMembers (G.key ψ)

variable {L G} {ψ : G.Param}

theorem WordPacket.residual (smaller : ∀ H : Index (Quadratic W), H.Smaller G →
    ∀ φ, L.WordPacket H φ) {K : Option (Quadratic W)} (y : Key K) (hy : y.G.Smaller G) :
    (L.row.transfer K).ECR2 y ∧ ((L.table K).packet y).ConstantOnFibers := by
  obtain ⟨H,rfl,φ⟩ := y
  exact ⟨(smaller H hy φ).relations.1.2.2,(smaller H hy φ).constant⟩

private theorem of_descent (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (ψ : G.Param) (T : (L.ops G.extension).DescentTests (G.key ψ)) :
    L.Relations G ψ ∧ ((L.table G.extension).packet (G.key ψ)).ConstantOnFibers ∧
      (L.ops G.extension).Scalar (G.key ψ) := by
  obtain ⟨h₁,h₂,ha,_,hc,hs⟩ := T.relations
  let B := L.table G.extension
  let x := G.key ψ
  have hp : B.Paired x := ⟨L.presents _ x,fun j s =>
    PacketTable.character_sign (B := B) (P := B.P x) ((B.packet x).pairing j) s⟩
  exact ⟨⟨⟨hp,h₁,h₂⟩,ha⟩,hc,hs⟩

end Packet

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F))
    (G : Index (Quadratic (localWeilGroup F)))

/-- Either the distinct good comparison on the whole group, or linear
strings together with supported word and product comparisons. -/
def WordAt (ψ : G.Param) : Prop :=
  ((L.table G.extension).DistinctGood (G.key ψ) ∧ L.WholeTests G ψ) ∨
    L.row.TowerStrings.{u,v,w,i,max (u+1) r,o,a} F G.extension ∧
      ∃ f, PacketTable.Transfers.Operators.WordTests.{u,v,w,i,u,max (u+1) r,o,a}
        (L.row.ops G.extension) (G.key ψ) f

variable {F L G} {ψ : G.Param} {C D : Comparisons (localWeilGroup F)}

theorem PureRange.word (P : L.PureRange C G) (below : (L.row.componentClaims D).Below G)
    (smaller : ∀ H : Index (Quadratic (localWeilGroup F)), H.Smaller G → ∀ φ, L.WordPacket H φ)
    (mixed : ¬ G.Tempered ψ → ¬ G.CoTempered ψ → L.WordAt F G ψ) : L.WordPacket G ψ := by
  by_cases hm : ¬ G.Tempered ψ ∧ ¬ G.CoTempered ψ
  · rcases mixed hm.1 hm.2 with ⟨hg,whole⟩ | ⟨strings,f,T⟩
    · have s := P.selected (ψ := ψ) (fun _ _ => Or.inl ⟨hg,whole⟩)
      refine ⟨s.point,s.relations,s.constant,s.scalar,s.tempered,?_⟩
      rintro _ _ ⟨q,hq⟩
      exact (@IsEmpty.false _ hg.noProper (q.proper hq)).elim
    have norm := T.normalized (WordPacket.residual smaller)
    let B := L.table G.extension
    have hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b := by
      obtain ⟨_,_,M,_⟩ := strings
      exact fun b => (M.dual G rfl b).dim
    have supp := supported_of_strings.{u,v,w,i,max (u+1) r,o,a} below strings hd norm
    obtain ⟨rel,hc,hs⟩ := of_descent L.row G ψ (supp.tests hd)
    refine ⟨(L.relations_row P.endpoint G ψ).mp rel,rel,hc,hs,fun ht => (hm.1 ht).elim,?_⟩
    rintro _ _ ⟨q,hq⟩
    have forms := L.row.proper_ind_unitary.{u,v,w,i,max (u+1) r,o,a} F below strings ψ
    exact (norm.positive hd q hq (forms (q.proper hq) _ (norm.normalized q hq))).2
  have s := P.selected (ψ := ψ) (fun ht hc => (hm ⟨ht,hc⟩).elim)
  exact ⟨s.point,s.relations,s.constant,s.scalar,s.tempered,fun ht hc => (hm ⟨ht,hc⟩).elim⟩

end LocalSystem
end Langlands.Endoscopy.Classification
