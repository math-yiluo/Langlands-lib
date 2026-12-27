import Langlands.Endoscopy.Classification.SelectedMixed
import Langlands.Endoscopy.Classification.SpanningPackets
import Langlands.Endoscopy.Classification.PadicLateProof

/-! # Local packet relations and positive forms in arbitrary degree -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local Index SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v w i g r o a e₀ j₀ z₀ b₀ l₀

section Local
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.Transfers.Operators
open TraceScalarProof
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators} {x : Key K}

/-- Use independence of the actual character functions on compactly supported
locally constant tests. Regularity of the chosen Haar measure is unnecessary. -/
theorem ALIR.scalar_of_free (ha : R.ALIR x) (he : D.ECR2 x)
    (hm : (B.packet x).MultiplicityFree) : R.Scalar x := by
  intro p
  obtain ⟨N,⟨⟨S⟩,hn⟩⟩ := ha.1 p
  refine ⟨N,⟨⟨S⟩,hn⟩,?_⟩
  choose c hc using summand_scalar R N S hm
  apply acts_of_scalars R N c hc
  intro z k
  let q := fun j : N.Occ => N.label ((B.packet p.residual).label j.1) j.2
  have hi : LinearIndependent ℂ (B.S.theta (B.P x).group ∘ q) :=
    LinearIndependent.comp (localIndependence.2 B x) q (label_injective N hm)
  apply sub_eq_zero.mp
  refine Fintype.linearIndependent_iff.mp hi
    (fun j => c z j - B.sign x (N.matchOcc j) (p.component z)) ?_ k
  funext f
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply,
    sub_mul, Finset.sum_sub_distrib]
  have h : (∑ j : (B.packet x).Occ, B.sign x j (p.component z) *
      B.S.theta (B.P x).group ((B.packet x).label j) f) = R.traceSum p z f :=
    ((localIntertwining R x he).2.mp ha).2 p z f
  rw [characters_eq_sum N z f, traceSum_eq_sum R N S z (c z) (fun j y => hc z j _ y) f] at h
  exact sub_eq_zero.mpr h.symm

end PacketTable.Transfers.Operators

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W))

/-- At a distinct good parameter one can also use just single matching
pairs and an assigned isolation. -/
def MixedAt (ψ : G.Param) : Prop :=
  ((L.table G.extension).DistinctGood (G.key ψ) ∧ L.WholeTests G ψ) ∨
    (L.row.ops G.extension).SelectedMixed (G.key ψ)

/-- The local output before applying the earlier global fibre or the
induction argument for non-tempered proper parameters. -/
structure SelectedPacket (ψ : G.Param) : Prop where
  point : L.PointRelations G ψ
  relations : L.row.Relations G ψ
  constant : ((L.table G.extension).packet (G.key ψ)).ConstantOnFibers
  scalar : (L.ops G.extension).Scalar (G.key ψ)
  tempered : G.Tempered ψ → (L.table G.extension).UnitaryMembers (G.key ψ)
  mixed : ¬ G.Tempered ψ → ¬ G.CoTempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
    (L.row.ops G.extension).NormalizedInduction (G.key ψ)

variable {L G} {C : Comparisons W} {ψ : G.Param}

theorem PureRange.selected (P : L.PureRange C G)
    (mixed : ¬ G.Tempered ψ → ¬ G.CoTempered ψ → L.MixedAt G ψ) : L.SelectedPacket G ψ := by
  have conv := L.relations_row P.endpoint G ψ
  have temp := fun ht => (P.tempered ψ ht).2
  have const (hm : ((L.table G.extension).packet (G.key ψ)).MultiplicityFree) :
      ((L.table G.extension).packet (G.key ψ)).ConstantOnFibers :=
    fun _ _ eq => congrArg _ (hm eq)
  by_cases hc : G.CoTempered ψ
  · obtain ⟨pt,free,act⟩ := P.co ψ hc
    exact ⟨pt,conv.mpr pt,const free,act,temp,fun _ hn => (hn hc).elim⟩
  by_cases ht : G.Tempered ψ
  · have rel := P.packet.1 ψ ht
    have free := (P.tempered ψ ht).1
    exact ⟨conv.mp rel,rel,const free,rel.2.scalar_of_free rel.1.2.2 free,temp,fun hn => (hn ht).elim⟩
  rcases mixed ht hc with ⟨good,model,Z,E,assigned,tests⟩ | h
  · have H : (L.row.ops G.extension).WholeModel (G.key ψ) :=
      ⟨model.model,model.unit,model.extension⟩
    obtain ⟨rel,act⟩ := L.row.isolated_relations (G := G) (ψ := ψ) good H assigned tests
    exact ⟨conv.mp rel,rel,model.constantOnFibers,act,temp,fun _ _ hn => (hn good).elim⟩
  obtain ⟨rel,_,hconst,act,ind⟩ := selected_relations (L := L.row) (G := G) (ψ := ψ) h
  exact ⟨conv.mp rel,rel,hconst,act,temp,fun _ _ => ind⟩

theorem SelectedPacket.positive (P : L.SelectedPacket G ψ)
    (src : L.EarlierAt.{u,v,w,i,g,r,o,a,e₀,j₀,z₀,b₀} G ψ)
    (proper : ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      (L.table G.extension).UnitaryMembers (G.key ψ)) :
    (L.table G.extension).UnitaryMembers (G.key ψ) := by
  by_cases ht : G.Tempered ψ
  · exact P.tempered ht
  by_cases hd : (L.table G.extension).DistinctGood (G.key ψ)
  · have pos : 0 < G.degree := by
      by_contra! zero
      exact ht (small_parameters (by omega : G.degree ≤ 1) ψ).1
    obtain ⟨X,disc,he⟩ := src ⟨pos,ht,hd⟩
    exact X.unitary_members pos (X.extract P.relations.1.2.2 he) disc
  exact proper ht hd

end LocalSystem
end Local

namespace LocalSystem
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F)}
    {G : Index (Quadratic (localWeilGroup F))} {ψ : G.Param} {C : Comparisons (localWeilGroup F)}

theorem SelectedPacket.unitary (P : L.SelectedPacket G ψ)
    (below : (L.row.componentClaims C).Below G)
    (src : L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} G ψ)
    (mixed : ¬ G.Tempered ψ → ¬ G.CoTempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      L.row.TowerStrings.{u,v,w,i,max (u+1) r,o,a} F G.extension)
    (co : G.CoTempered ψ → ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      ParabolicChart.OrdinaryInductionTraceStatement.{u,max (u+1) r} ∧
        L.row.TowerStrings.{u,v,w,i,max (u+1) r,o,a} F G.extension ∧
          (L.row.ops G.extension).SpanningInduction.{u,v,w,i,u,max (u+1) r,o,a,l₀} (G.key ψ)) :
    (L.table G.extension).UnitaryMembers (G.key ψ) := by
  apply P.positive src
  intro ht hd
  by_cases hc : G.CoTempered ψ
  · obtain ⟨tr,strings,span⟩ := co hc ht hd
    exact LocalSystem.unitary_of_spanning.{u,v,w,i,max (u+1) r,o,a,l₀} below strings P.relations tr span
  obtain ⟨E,hE⟩ := L.row.of_towerStrings F (mixed ht hc hd)
  exact L.row.component_unitary_of_induction below ψ
    ((lateSpeh (L.row.ops G.extension).linear E).2 (G.key ψ) (hE _) (P.mixed ht hc hd))

end LocalSystem
end Langlands.Endoscopy.Classification
