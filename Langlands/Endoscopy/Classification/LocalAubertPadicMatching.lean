import Langlands.Endoscopy.Classification.LocalAubertComponentMatching
import Langlands.Endoscopy.Classification.PadicCoRows

/-! The co-tempered character and scalar relations with normalized ordered matches. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalSystem
open Langlands.Weil.Local Tempered Tempered.InducedLabels CoTempered PacketTable PacketTable.Orbital
open scoped Classical PadicField.CanonicalLocalField
set_option autoImplicit false
universe u v w i g r o a l b m d h f j k n z y s t q

section Ranges
variable {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W))

/-- The component subset in the whole tempered range and characters for the
other indices of the same degree. -/
def ComponentSupplement : Prop :=
  (∀ H : Index (Quadratic W), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
    (L.table H.extension).ComponentTemperedSubset (H.key φ)) ∧
  ∀ H : Index (Quadratic W), H.degree = G.degree → H ≠ G → ∀ φ, H.Tempered φ →
    L.row.Character H φ

theorem component_supplement (C : Comparisons W)
    (hh : (L.row.componentClaims C).Hypothesis1104 G) :
    L.ComponentSupplement G ↔ (L.row.componentClaims C).Hypothesis511 G := by
  rw [L.row.componentHypothesis511_iff C G]
  have packet := (L.row.componentHypothesis1104_iff C G).mp hh
  constructor
  · rintro ⟨sub,other⟩ H le φ ht
    refine ⟨?_,sub H le φ ht⟩
    rcases le.lt_or_eq with lt|eq
    · exact (packet.2 H lt φ).1
    by_cases h : H = G
    · subst H
      exact (packet.1 φ ht).1
    exact other H eq h φ ht
  · intro temp
    exact ⟨fun H le φ ht => (temp H le φ ht).2, fun H eq _ φ ht => (temp H eq.le φ ht).1⟩

end Ranges

section Fixed
variable {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W)
    (G : Index (Quadratic W)) (P : StarPlace.{t,u} W)
    (U : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree)

theorem component_orbital1104
    (pr : PrincipalReductionStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d,l})
    (geo : L.StageGeometry.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P U)
    (out : (U G.extension).AssignedOutside)
    (twists : L.ComponentTwists.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P U)
    (ref : (L.row.transfer G.extension).ReferenceTests G.degree)
    (C : Comparisons W) (hh : (L.row.componentClaims C).Hypothesis1104 G)
    (supp : L.ComponentSupplement G) : L.ComponentOrbital.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P U := by
  have temp := (L.component_supplement G C hh).mp supp
  exact L.component_orbital G P U pr geo out twists
    ((L.row.componentHypothesis511_iff C G).mp temp) ref

variable {L G P U}

/-- Apply a fixed table's orbital conclusion to a prescribed split,
including the actual two twisted keys and the embedding they induce. -/
theorem ComponentOrbital.split (orb : L.ComponentOrbital.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P U)
    (ψ : G.Param) (c : G.CoTempered ψ) :
    let B := L.table G.extension
    let V := L.transfer G.extension
    let x := G.key ψ
    ∀ s (p : (B.P x).Split s) (y z : Key G.extension)
      (hp : (B.P y).group = p.pos.param.group) (hn : (B.P z).group = p.neg.param.group)
      (bp : (B.P y).blocks = p.pos.param.blocks) (bn : (B.P z).blocks = p.neg.param.blocks)
      (e : V.transfer.Embedding (B.P x).group p.pos.param.group p.neg.param.group)
      (he : V.transfer.induced _ _ _ p.pos.eta p.neg.eta e),
      let q := prescribe V p y z hp hn bp bn e he
      q.pos.key = y ∧ q.neg.key = z ∧
      q.pos.factor.eta = p.pos.eta ∧ q.neg.factor.eta = p.neg.eta ∧
      y.G.degree + z.G.degree = G.degree ∧
      ((B.P x).family.centralRelations.mkQ s ≠ 0 →
        y.G.degree < G.degree ∧ z.G.degree < G.degree) ∧
      ∃ J : Charts P.F.Carrier V q, J.OnTable ∧
        (U G.extension).OrderedPackets V le_rfl c q J := by
  intro B V x s p y z hp hn bp bn e he q
  have dim := (localFactors B).2.2 (select V q) x s
  have sel : (select V q).choice x s = q := by simp [select]
  rw [sel] at dim
  exact ⟨rfl,rfl,rfl,rfl,dim.1,dim.2.1,(orb.2 ψ c).2.2.2 s q⟩

end Fixed

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F))
    (G : Index (Quadratic (localWeilGroup F))) (P : StarPlace.{u,u} (localWeilGroup F))
    (U : ∀ K, (L.table K).AubertFamily.{u,v,w,i,u,max (u+1) r,o,l} G.degree)

/-- The geometric witnesses in `PadicCoRows` with the choice of place and
Aubert family made explicit, augmented by normalized twist data. -/
structure PadicOrbitalRows : Prop where
  pairings : StarTablePairings L.row G
  generators : GeneratorSupplements.{u,u,v,w,i,u,max (u+1) r,o,a,y,s,t,q,u,u} L.row G
  spans : L.row.OverlapSpans G
  geometric : L.StageGeometry.{u,v,w,i,u,r,o,a,u,l,b,m,d} G P U
  outside : (U G.extension).AssignedOutside
  towers : L.row.CoTowers.{u,v,w,i,u,max (u+1) r,o,a,l,h,f,j,k,n,z} G (U G.extension)
  twists : L.ComponentTwists.{u,v,w,i,u,r,o,a,u,l,b,m,d} G P U

variable {F L G P U} {row : TablePlace.{u,v,w,i,u,max (u+1) r,o,a} → Prop → Prop}
    {C : Comparisons (localWeilGroup F)}
    (rules : PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q} row)
    (rows : ∀ N, N ≤ G.degree → L.row.PadicRows.{u,v,w,i,max (u+1) r,o,a} F C row N)
    (below : (L.row.componentClaims C).Below G)
    (data : L.PadicOrbitalRows.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q} F G P U)

include data in
theorem PadicOrbitalRows.coRows : L.PadicCoRows.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q} F G :=
  ⟨data.pairings,data.generators,data.spans,P,U,data.geometric,data.outside,data.towers⟩

include rules rows below data in
/-- The same assignment supplies the normalized ordered character identities
and the scalar deduction. Only the lower degrees contribute late comparisons. -/
theorem PadicCoPrinciples.orbital :
    let A := L.row.componentClaims C
    A.Hypothesis1104 G ∧ L.ComponentSupplement G ∧ A.Hypothesis511 G ∧
    L.ComponentOrbital.{u,v,w,i,u,r,o,a,u,l,b,m,d} G P U ∧
    A.CoStage G ∧ A.BridgeInputs G ∧ A.CoRelations G ∧ L.PointCoStage G := by
  have early := rules.earlyRows (G := G) (L := L) (F := F) (C := C) rows
  have e := (early G le_rfl).early rules.steps
  have tests := data.generators.tests rules.generators rules.steps early below data.pairings
  obtain ⟨hp,_,ht⟩ := L.row.componentBoundary C G below e
  have hh := (L.row.componentHypothesis1104_iff C G).mpr hp
  have temp := (L.row.componentHypothesis511_iff C G).mpr ht
  have supp := (L.component_supplement G C hh).mpr temp
  have orb := L.component_orbital1104 G P U rules.principal data.geometric data.outside data.twists
    (L.row.referenceTests_of_letters G below e tests data.spans) C hh supp
  have scalar := L.row.scalar_of_towers G (U G.extension) componentScalarReduction hp ht
    data.pairings data.towers orb.1
  have co : (L.row.componentClaims C).CoStage G := by
    intro ψ c
    obtain ⟨Y,_,_,char,_,free,_⟩ := (orb.2 ψ c).1
    exact ⟨char,free,scalar ψ c⟩
  have bridge := L.row.componentBridge C G co
  exact ⟨hh,supp,temp,orb,co,bridge.1,bridge.2,
    (L.pointCoStage_iff C G data.generators.endpoint).mpr co⟩

end Langlands.Endoscopy.Classification.LocalSystem
