import Langlands.Endoscopy.Classification.ComponentAubert
import Langlands.Endoscopy.CoTempered.ComponentScalarReduction
import Langlands.Endoscopy.CoTempered.StarJacquetTable

/-! # Both co-tempered conclusions on the original local system -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable PacketTable.AubertFamily CoTempered
open scoped Classical PadicField.CanonicalLocalField
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a t l b m d h f j k n z
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.AubertFamily
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {N : ℕ}
    (U : B.AubertFamily.{u,v,w,i,g,r,o,l} N)

/-- The packet prescription only where a co-tempered key is new. -/
def AssignedOutside : Prop :=
  ∀ (x : Key K) h c, ¬ x.G.Tempered x.ψ → (U.source x h c).Assigned U.J

theorem installed_outside : U.installed.AssignedOutside := by
  intro x h c ht
  unfold AubertRow.Assigned
  rw [U.packet_eq x h c, U.extend_new h c ht]
  exact ⟨Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩

theorem assignedOutside_iff : U.AssignedOutside ↔
    ∀ x, (U.extend.packet x).Matches (B.packet x) (Equiv.refl _) (AddEquiv.refl _) := by
  constructor
  · intro ho x
    by_cases ht : x.G.Tempered x.ψ
    · rw [U.extend_tempered ht]
      exact ⟨Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩
    by_cases hc : x.G.degree ≤ N ∧ x.G.CoTempered x.ψ
    · rw [U.extend_new hc.1 hc.2 ht]
      exact ho x hc.1 hc.2 ht
    rw [U.extend_outside hc]
    exact ⟨Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩
  · intro hm x h c ht
    have e := hm x
    rw [U.extend_new h c ht] at e
    exact e

theorem assigned_of_overlap (out : U.AssignedOutside) (ho : U.Overlap) : U.Assigned := by
  intro x h c
  by_cases ht : x.G.Tempered x.ψ
  · exact ho x h c ht
  · exact out x h c ht

end PacketTable.AubertFamily

namespace LocalSystem
section Towers
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W))
    (U : (L.table G.extension).AubertFamily.{u,v,w,i,g,r,o,l} G.degree)

/-- Realizations for all presentations and towers for all their splittings,
with the same Aubert family at the one-block stages. -/
def CoTowers : Prop :=
  let B := L.table G.extension
  let R := L.ops G.extension
  ∀ ψ, G.CoTempered ψ → U.Assigned →
    R.Compatible (G.key ψ) ∧
    ∀ (p : B.Presentation (G.key ψ)) (N : p.Counts), R.Realizes p N → ∀ S : R.Splitting p N,
      HasTower.{u,v,w,i,g,r,o,a,k,n,z} R p N S (DiagramStages.{u,v,w,i,g,r,o,a,l,h,f,j} R G U)

theorem scalar_of_towers (red : ComponentScalarReductionStatement.{u,v,w,i,g,r,o,a,l,h,f,j,k,n,z})
    (hp : L.PacketInput G) (ht : L.ComponentTemperedInput G) (bij : StarTablePairings L G)
    (towers : L.CoTowers.{u,v,w,i,g,r,o,a,l,h,f,j,k,n,z} G U) (ha : U.Assigned) :
    ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ) := by
  intro ψ c
  obtain ⟨compat, tower⟩ := towers ψ c ha
  exact red L G ψ c U hp ht bij ha compat tower
end Towers

variable (L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W)
    (G : Index (Quadratic W)) (P : StarPlace.{t,u} W)
    (pr : PrincipalReductionStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d,l})
    (ord : OrderedAubertStatement.{u,v,w,i,g,max g (t+1) r,o,a,l})
    (F : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree)
    (geo : L.StageGeometry.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P F)
    (out : (F G.extension).AssignedOutside)
include pr ord geo out

/-- The same packet assignment works at every target key, with both
normalizations and both geometric transfer identities. -/
theorem characters_on_table (ht : L.row.ComponentTemperedInput G)
    (ref : (L.row.transfer G.extension).ReferenceTests G.degree) :
    (F G.extension).Assigned ∧ ∀ (ψ : G.Param) (c : G.CoTempered ψ),
      ∃ Y : GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} L ψ c P,
        Y.U = F G.extension ∧ Y.Conclusion := by
  have ha := (F G.extension).assigned_of_overlap out (L.overlap_component G P pr ord F geo ht ref)
  obtain ⟨Y,same⟩ := StageGeometry.target L G P F geo
  refine ⟨ha, fun ψ c => ⟨Y ψ c, same ψ c, ?_⟩⟩
  exact (Y ψ c).of_component pr ord ht ((same ψ c).symm ▸ ha)

/-- Use the character construction to supply the assignment for the scalar
argument. The scalar implication may also use both induction hypotheses. -/
theorem coStage_on_table (C : Comparisons W) (hp : L.row.PacketInput G)
    (ht : L.row.ComponentTemperedInput G) (ref : (L.row.transfer G.extension).ReferenceTests G.degree)
    (scalar : L.row.PacketInput G → L.row.ComponentTemperedInput G → (F G.extension).Assigned →
      ∀ ψ, G.CoTempered ψ → (L.row.ops G.extension).Scalar (G.key ψ)) :
    (L.row.componentClaims C).CoStage G := by
  obtain ⟨ha, chars⟩ := L.characters_on_table G P pr ord F geo out ht ref
  intro ψ c
  obtain ⟨Y, _, _, char, _, free, _⟩ := chars ψ c
  exact ⟨char, free, scalar hp ht ha ψ c⟩

/-- Simultaneous application at the current degree. -/
theorem coStage_of_letters {C : Comparisons W} (below : (L.row.componentClaims C).Below G)
    (early : L.row.ComponentEarly C G) (tests : L.row.TemperedGeneratorTests G)
    (spans : L.row.OverlapSpans G) (bij : StarTablePairings L.row G)
    (red : ComponentScalarReductionStatement.{u,v,w,i,g,max g (t+1) r,o,a,l,h,f,j,k,n,z})
    (towers : L.row.CoTowers.{u,v,w,i,g,max g (t+1) r,o,a,l,h,f,j,k,n,z} G (F G.extension)) :
    (L.row.componentClaims C).CoStage G := by
  obtain ⟨hp,_,ht⟩ := L.row.componentBoundary C G below early
  apply L.coStage_on_table G P pr ord F geo out C hp ht
    (L.row.referenceTests_of_letters G below early tests spans)
  intro packet tempered
  exact L.row.scalar_of_towers G (F G.extension) red packet tempered bij towers

end LocalSystem
end Langlands.Endoscopy.Classification
