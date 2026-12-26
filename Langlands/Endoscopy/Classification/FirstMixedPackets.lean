import Langlands.Endoscopy.Classification.PureRows
import Langlands.Endoscopy.Classification.WholeIsolation

/-! # Pointwise isolation in the first two mixed degrees -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalSystem
open Langlands.Weil.Local Index Tempered Tempered.InducedLabels SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
universe u v w i g r o a l b m d h f j k n z y s t q e₀ j₀ z₀ b₀

section Local
variable {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (C : Comparisons W) (G : Index (Quadratic W))

/-- The local results available before choosing any mixed key. -/
structure PureRange : Prop where
  endpoint : ∀ K, (L.table K).TrivialEndpoint
  restricted : C.restricted G
  packet : L.row.PacketInput G
  tempered : ∀ ψ, G.Tempered ψ → ((L.table G.extension).packet (G.key ψ)).MultiplicityFree ∧
      (L.table G.extension).UnitaryMembers (G.key ψ)
  co : L.PointCoStage G

/-- The additional input at a single mixed key. The comparisons use row indices. -/
def IsolationAt (ψ : G.Param) : Prop :=
  let B := L.table G.extension
  let x := G.key ψ
  B.PairedModels x ∧ (L.ops G.extension).WholeModel x ∧
    ∃ (Z : B.Provisional x) (E : Z.Isolation), E.Assigned ∧ Z.Comparisons (L.row.transfer G.extension)

/-- The character on occurrences descends to labels, with both normalizations
of the distributional relations. Only a purely tempered key can need regularity. -/
structure FirstPacket (ψ : G.Param) : Prop where
  point : L.PointRelations G ψ
  relations : L.row.Relations G ψ
  constant : ((L.table G.extension).packet (G.key ψ)).ConstantOnFibers
  scalar : (G.Tempered ψ → ¬ G.CoTempered ψ → ((L.table G.extension).group (G.key ψ)).haar.Regular) →
    (L.ops G.extension).Scalar (G.key ψ)
  tempered : G.Tempered ψ → (L.table G.extension).UnitaryMembers (G.key ψ)
  global : ¬ G.Tempered ψ → ¬ G.CoTempered ψ → L.GlobalCase G ψ

variable {L C G} {ψ : G.Param}

theorem PureRange.atKey (P : L.PureRange C G) (hd : G.degree ≤ 5)
    (mixed : ¬ G.Tempered ψ → ¬ G.CoTempered ψ → L.IsolationAt G ψ) :
    L.FirstPacket G ψ := by
  have conv := L.relations_row P.endpoint G ψ
  have temp := fun ht => (P.tempered ψ ht).2
  have const (hm : ((L.table G.extension).packet (G.key ψ)).MultiplicityFree) :
      ((L.table G.extension).packet (G.key ψ)).ConstantOnFibers :=
    fun _ _ eq => congrArg _ (hm eq)
  by_cases hc : G.CoTempered ψ
  · obtain ⟨pt,free,act⟩ := P.co ψ hc
    exact ⟨pt,conv.mpr pt,const free,fun _ => act,temp,fun _ hn => (hn hc).elim⟩
  by_cases ht : G.Tempered ψ
  · have rel := P.packet.1 ψ ht
    have free := (P.tempered ψ ht).1
    refine ⟨conv.mp rel,rel,const free,?_,temp,fun hn => (hn ht).elim⟩
    intro reg
    exact ((L.row.ops G.extension).scalar_iff_alir_of_free free (reg ht hc) rel.1.2.2).mpr rel.2
  obtain ⟨dual,model,Z,E,assigned,tests⟩ := mixed ht hc
  have hg := L.mixed_globalCase hd ht hc dual
  have rowModel : (L.row.ops G.extension).WholeModel (G.key ψ) :=
    ⟨model.model,model.unit,model.extension⟩
  obtain ⟨rel,act⟩ := L.row.isolated_relations (G := G) (ψ := ψ) hg.2.2 rowModel assigned tests
  exact ⟨conv.mp rel,rel,model.constantOnFibers,fun _ => act,temp,fun _ _ => hg⟩

/-- Proper co-tempered keys outside the tempered range are the only ones
that may still need a separate unitarity calculation. -/
theorem FirstPacket.unitary (P : L.FirstPacket G ψ)
    (src : L.EarlierAt.{u,v,w,i,g,r,o,a,e₀,j₀,z₀,b₀} G ψ)
    (proper : G.CoTempered ψ → ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      (L.table G.extension).UnitaryMembers (G.key ψ)) :
    (L.table G.extension).UnitaryMembers (G.key ψ) := by
  by_cases ht : G.Tempered ψ
  · exact P.tempered ht
  by_cases hg : L.GlobalCase G ψ
  · obtain ⟨X,disc,he⟩ := src hg
    exact X.unitary_members hg.1 (X.extract P.relations.1.2.2 he) disc
  have pos : 0 < G.degree := by
    by_contra! zero
    exact ht (small_parameters (by omega : G.degree ≤ 1) ψ).1
  exact proper (Classical.byContradiction fun hc => hg (P.global ht hc)) ht (fun good => hg ⟨pos,ht,good⟩)

end Local

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F)}
    {C : Comparisons (localWeilGroup F)} {G : Index (Quadratic (localWeilGroup F))}
    {row : TablePlace.{u,v,w,i,u,max (u+1) r,o,a} → Prop → Prop} {N : ℕ}
    (rules : PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q} row)
    (inputs : L.PureRowsThrough.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,e₀,j₀,z₀,b₀}
      F C row N)
    (prior : L.PadicPrior.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C N)

include rules inputs

theorem PadicCoPrinciples.pureRange (le : G.degree ≤ N)
    (below : (L.row.componentClaims
      (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C)).Below G) :
    L.PureRange C G := by
  let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
  have rows : ∀ n, n ≤ G.degree → L.row.PadicRows.{u,v,w,i,max (u+1) r,o,a} F D row n :=
    fun n hn => inputs.tempered n (hn.trans le)
  obtain ⟨er,step⟩ := (rules.binary F L.row D row).2 G.degree (rows _ le_rfl) G rfl
  obtain ⟨early,tests⟩ := step rules.steps
  have res := early.restricted G rfl below
  obtain ⟨hp,_,ht⟩ := er.inputs rules.steps below
  have data := inputs.aux G le below hp ((L.row.componentHypothesis511_iff D G).mpr ht)
  obtain ⟨_,_,_,_,_,_,pc⟩ := rules.co rows below data
  exact ⟨data.generators.endpoint,res,hp,fun ψ hψ =>
    ⟨(early.tempered G rfl below res ψ hψ).2.1,(tests below ψ hψ).2⟩,pc⟩

include prior

/-- The first mixed degree needs isolation only for the key being evaluated. -/
theorem PadicCoPrinciples.firstPacket (hd : N ≤ 4) (dual : N = 4 → L.DualDimensions)
    (le : G.degree ≤ N) (ψ : G.Param)
    (mixed : L.PureRange C G → ¬ G.Tempered ψ → ¬ G.CoTempered ψ → L.IsolationAt G ψ) :
    L.FirstPacket G ψ := by
  have P := rules.pureRange inputs le (rules.belowFour inputs prior hd dual le)
  exact P.atKey (by omega) (mixed P)

theorem PadicCoPrinciples.firstMixedPlane (hn : N = 4) (dual : L.DualDimensions)
    (iso : L.PureRange C (oddSO 2) → L.IsolationAt (oddSO 2) (mixedPlane (localWeilGroup F))) :
    let ψ := mixedPlane (localWeilGroup F)
    L.PointRelations (oddSO 2) ψ ∧ L.row.Relations (oddSO 2) ψ ∧
      (L.ops none).Scalar ((oddSO 2).key ψ) ∧
      ((L.table none).packet ((oddSO 2).key ψ)).ConstantOnFibers ∧
      (L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} (oddSO 2) ψ →
        (L.table none).UnitaryMembers ((oddSO 2).key ψ)) := by
  intro ψ
  have P := rules.firstPacket inputs prior hn.le (fun _ => dual) (G := oddSO 2) hn.ge ψ
    (fun h _ _ => iso h)
  exact ⟨P.point,P.relations,P.scalar (fun ht => (mixedPlane_not_tempered _ ht).elim),P.constant,
    fun src => P.unitary src (fun hc => (mixedPlane_not_coTempered _ hc).elim)⟩

end Langlands.Endoscopy.Classification.LocalSystem
