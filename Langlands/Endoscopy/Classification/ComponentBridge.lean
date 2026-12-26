import Langlands.Endoscopy.Classification.ComponentSystem
import Langlands.Endoscopy.Classification.LocalAubertRangeProof
import Langlands.Endoscopy.Classification.TraceScalarProof

/-! # Co-tempered intertwining on the common table -/

noncomputable section
namespace Langlands.Endoscopy.Classification
set_option autoImplicit false
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.Transfers.Operators
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} (R : D.Operators) {x : Key K}

/-- Separation holds for every count matching the target packet, even before
choosing a splitting of the induction. -/
theorem separated_counts (hm : (B.packet x).MultiplicityFree) (p : B.Presentation x)
    (N : p.Counts) : N.MultiplicityFree ∧ N.Disjoint := by
  have inj := TraceScalarProof.label_injective N hm
  constructor
  · rintro _ ⟨j, rfl⟩ b c e
    exact eq_of_heq (Sigma.mk.inj (@inj ⟨j,b⟩ ⟨j,c⟩ e)).2
  · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ ne b c e
    exact ne (congrArg (B.packet p.residual).label
      (Sigma.mk.inj (@inj ⟨j,b⟩ ⟨k,c⟩ e)).1)

/-- At a multiplicity-free target with regular Haar measure the distributional
identity also gives the scalar on *every* splitting of the same induction. -/
theorem scalar_iff_alir_of_free (hm : (B.packet x).MultiplicityFree)
    (reg : (B.group x).haar.Regular) (he : D.ECR2 x) : R.Scalar x ↔ R.ALIR x := by
  refine ⟨R.alir_of_scalar localIntertwining he, fun ha p => ?_⟩
  obtain ⟨N, hn⟩ := ha.1 p
  exact ⟨N, hn, traceScalar R x reg he ha hm p N hn.1⟩

end PacketTable.Transfers.Operators

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W) (G : Index (Quadratic W))

/-- Pass from the two co-tempered conclusions to both the separation
conditions and the distributional identities on the same system. -/
theorem componentBridge (co : (L.componentClaims C).CoStage G) :
    (L.componentClaims C).BridgeInputs G ∧ (L.componentClaims C).CoRelations G := by
  let R := L.ops G.extension
  constructor
  · intro ψ c
    obtain ⟨_,hm,hs⟩ := co ψ c
    have h (p : (L.table G.extension).Presentation (G.key ψ)) :
        ∃ N, R.Realizes p N ∧ N.MultiplicityFree ∧ N.Disjoint := by
      obtain ⟨N, hn, _⟩ := hs p
      exact ⟨N, hn, PacketTable.Transfers.Operators.separated_counts hm p N⟩
    exact ⟨fun p => (h p).imp fun _ r => ⟨r.1,r.2.1⟩,
      fun p => (h p).imp fun _ r => ⟨r.1,r.2.2⟩⟩
  · intro ψ c
    obtain ⟨hc,_,hs⟩ := co ψ c
    exact ⟨hc, R.alir_of_scalar localIntertwining hc.2.2 hs⟩

/-- Both character relations and the distributional identity with subgroup
indices, together with multiplicity one and the scalar on the summands. -/
def PointCoStage : Prop :=
  ∀ ψ, G.CoTempered ψ → L.PointRelations G ψ ∧
    ((L.table G.extension).packet (G.key ψ)).MultiplicityFree ∧ (L.ops G.extension).Scalar (G.key ψ)

/-- The scalar action is unchanged when passing from row matching to point
matching. The additional distributional assertion follows by taking traces. -/
theorem pointCoStage_iff (ep : ∀ K, (L.table K).TrivialEndpoint) :
    L.PointCoStage G ↔ (L.row.componentClaims C).CoStage G := by
  constructor
  · intro hc ψ c
    obtain ⟨r,hm,hs⟩ := hc ψ c
    exact ⟨((L.relations_row ep G ψ).mpr r).1,hm,hs⟩
  · intro co ψ c
    obtain ⟨_,hm,hs⟩ := co ψ c
    exact ⟨(L.relations_row ep G ψ).mp ((L.row.componentBridge C G co).2 ψ c),hm,hs⟩

end LocalSystem
end Langlands.Endoscopy.Classification
