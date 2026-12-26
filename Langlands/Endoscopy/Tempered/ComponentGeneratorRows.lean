import Langlands.Endoscopy.Tempered.OrderedGeneratorTrace
import Langlands.Endoscopy.Classification.ResidualDeterminant

/-! # Determinant tests by induction on the tempered rows -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered InducedLabels
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u t v k i g r o a l f b d m n

variable {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))

/-- Additional data for the even orthogonal rows. In the induced branch it
suffices to have an ordered parabolic at one proper presentation. -/
structure GeneratorSupplements : Prop where
  endpoint : ∀ K, (L.table K).TrivialEndpoint
  regular : ∀ K (x : Key K), x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
    (L.table K).C.kind ((L.table K).P x).group = .evenO → ((L.table K).group x).haar.Regular
  proper : ∀ K (x : Key K), x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
    let B := L.table K
    let R := L.ops K
    B.C.kind (B.P x).group = .evenO →
    ∀ (q : B.Presentation x) (A : Presentations R q), ComponentInductionInput R q A →
      ∃ p : B.Presentation x, 0 < p.t ∧ OrderedGeneratorData.{u,t,v,k,i,g,r,o,a,l,f,b,d,m,n} R p
  isolated : ∀ K (x : Key K), x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
    let B := L.table K
    B.C.kind (B.P x).group = .evenO → 0 < x.G.degree →
    (∀ q : B.Presentation x, q.t = 0) →
    B.EvenAction x ∨ ∃ (Z : B.Provisional x) (E : Z.Isolation), E.Assigned ∧ Z.GeneratorTests

namespace GeneratorSupplements
variable {L G} {C : Comparisons V} {row : TablePlace.{t,v,k,i,g,max g r,o,a} → Prop → Prop}
    (data : GeneratorSupplements.{u,t,v,k,i,g,r,o,a,l,f,b,d,m,n} L G)
    (rules : GeneratorPrinciples.{u,t,v,k,i,g,r,o,a,l,f,b,d,m,n}) (principles : RowPrinciples row)
    (rows : ∀ H : Index (Quadratic V), H.degree ≤ G.degree → ComponentEarlyRows L C row H)
    (below : (L.componentClaims C).Below G) (bij : StarTablePairings L G)

private theorem at_zero {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    (ep : B.TrivialEndpoint) (x : Key K) (h : x.G.degree = 0) : ∀ z, z ∈ (B.group x).identity := by
  have hidx := B.pointIndex_of_degree_zero ep (B.P x).group (by rw [B.group_eq, h])
  rw [PacketTable.pointIndex, Subgroup.index_eq_one, Subgroup.eq_top_iff'] at hidx
  exact hidx

include bij in
private theorem residual {H : Index (Quadratic V)} (le : H.degree ≤ G.degree)
    (small : (L.componentClaims C).Below H)
    (ih : ∀ J : Index (Quadratic V), J.Smaller H → J.degree ≤ G.degree →
      ∀ ψ, J.Tempered ψ → (L.table J.extension).EvenAction (J.key ψ))
    {K : Option (Quadratic V)} (z : Key K) (lt : z.G.Smaller H) (ht : z.G.Tempered z.ψ) :
    let B := L.table K
    B.Paired z ∧ (L.transfer K).ECR2 z ∧ (B.packet z).MultiplicityFree ∧
      (OrderedSwap.Outer B z → B.PairingBijection z ∧ B.EvenAction z) := by
  obtain ⟨J,rfl,ψ⟩ := z
  obtain ⟨rel,free,_⟩ := L.component_smaller small (J.key ψ) lt ht
  have bound : J.degree ≤ G.degree := Nat.le_trans (Nat.le_of_lt lt) le
  exact ⟨rel.1.1,rel.1.2.2,free,fun _ => ⟨bij J bound ψ ht,ih J lt bound ψ ht⟩⟩

include data rules principles rows below bij in
/-- Each step uses determinant actions only at strictly smaller degrees. -/
theorem actions (H : Index (Quadratic V)) (le : H.degree ≤ G.degree) :
    ∀ φ, H.Tempered φ → (L.table H.extension).EvenAction (H.key φ) := by
  induction H using (measure (fun H : Index (Quadratic V) => H.degree)).wf.induction with
  | h H ih =>
    intro φ ht
    let B := L.table H.extension
    let R := L.ops H.extension
    let x := H.key φ
    have small : (L.componentClaims C).Below H := fun J hj => below J (Nat.lt_of_lt_of_le hj le)
    have restricted := (rows H le).restricted H rfl small
    have casesH := (rows H le).rows H rfl small restricted φ ht
    obtain ⟨rel,free,_⟩ := casesH.stage principles small restricted ht
    by_cases hz : H.degree = 0
    · exact PacketTable.evenAction_of_degree_zero (data.endpoint _) hz
    apply (PacketTable.evenAction_iff_generators (B := B) (x := x) free
      (data.regular _ x le ht) (fun _ => at_zero (data.endpoint _) x)).mpr
    intro he
    rcases casesH with ⟨q,A,hq,_⟩ | ⟨p,P,M,act⟩ | ⟨Z,E,_,_,_,_,⟨A⟩⟩
    · obtain ⟨p,pos,ord⟩ := data.proper _ x le ht he q A hq
      exact (R.generatorTests_iff p rel.2).mp (ord.tests rules (L.presents _) ht he
        (data.endpoint _) pos free (A.split p) (A.laws p)
        (fun z _ lt temp => residual bij le small ih z lt temp))
    · obtain ⟨_,_,_,_,even,_⟩ := componentStageOfAction principles.mark principles.general small ht act
      obtain ⟨_,_,_,_,⟨a⟩⟩ := even he
      exact a.generators
    · have empty (q : B.Presentation x) : q.t = 0 :=
        Nat.eq_zero_of_not_pos (fun h => Nat.lt_irrefl 0 (A.proper q h))
      rcases data.isolated _ x le ht he (Nat.pos_of_ne_zero hz) empty with even | ⟨_,_,ha,tests⟩
      · obtain ⟨_,_,_,_,⟨a⟩⟩ := even he
        exact a.generators
      · exact PacketTable.Provisional.generatorVanish ha tests

include data rules principles rows below bij in
/-- The identity presentation suffices to record all the tests after induction. -/
theorem tests : L.TemperedGeneratorTests G := by
  intro K x le ht B R he
  refine ⟨data.regular K x le ht he, at_zero (data.endpoint _) x, Or.inl ?_⟩
  obtain ⟨H,rfl,φ⟩ := x
  have small : (L.componentClaims C).Below H := fun J hj => below J (Nat.lt_of_lt_of_le hj le)
  have early := (rows H le).early principles
  have rel := (early.tempered H rfl small (early.restricted H rfl small) φ ht).1
  obtain ⟨_,_,_,_,⟨a⟩⟩ := data.actions rules principles rows below bij H le φ ht he
  let p := PacketTable.Presentation.whole (L.table H.extension) (H.key φ)
  exact ⟨p,((L.ops H.extension).generatorTests_iff p rel.2).mpr a.generators⟩

end GeneratorSupplements
end Langlands.Endoscopy.Tempered
