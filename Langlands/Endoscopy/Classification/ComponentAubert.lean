import Langlands.Endoscopy.Classification.AubertAtKey
import Langlands.Endoscopy.Classification.LocalAubertReference
import Langlands.Endoscopy.Tempered.GeneratorWords

/-! # Co-tempered character construction from the component tempered step -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalSystem
open Packet PacketTable PacketTable.AubertFamily CoTempered
open scoped Classical PadicField.CanonicalLocalField
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o a t l b m d
variable {W : Type u} [Group W] [TopologicalSpace W]

section Table
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W))

theorem componentThrough (ht : L.ComponentTemperedInput G) (K : Option (Quadratic W)) :
    (L.transfer K).TemperedThrough G.degree := by
  rintro ⟨H,rfl,φ⟩ le hφ
  obtain ⟨⟨_,h₁,h₂⟩,sub⟩ := ht H le φ hφ
  exact ⟨h₁,h₂,(((L.table _).componentSubset_iff _).mp sub).1⟩

/-- Extension does not change the component version of the tempered input,
even before the two assignments are identified on the intersection. -/
theorem extend_component {n : ℕ} (F : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,r,o,l} n)
    (R : ∀ K, ((F K).transfers (L.transfer K)).Operators) :
    (L.extend F R).row.ComponentTemperedInput G ↔ L.row.ComponentTemperedInput G := by
  refine forall_congr' fun H => imp_congr_right fun _ => forall_congr' fun φ =>
    imp_congr_right fun ht => ?_
  let U := F H.extension
  refine and_congr (U.tempered_iff (L.row.transfer _) (L.presents _) (x := H.key φ) ht) ?_
  change U.extend.ComponentTemperedSubset (H.key φ) ↔ (L.table H.extension).ComponentTemperedSubset _
  unfold PacketTable.ComponentTemperedSubset
  rw [U.extend_tempered ht]
  rfl

/-- The only additional geometric test condition on the overlap. -/
def OverlapSpans : Prop :=
  let B := L.table G.extension
  let D := L.transfer G.extension
  ∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.CoTempered x.ψ → x.G.Tempered x.ψ →
    B.S.SpansSupport (B.P x) (D.OverlapTest x)

theorem referenceTests_of_letters {C : Comparisons W} (below : (L.componentClaims C).Below G)
    (early : L.ComponentEarly C G) (tests : L.TemperedGeneratorTests G) (spans : L.OverlapSpans G) :
    (L.transfer G.extension).ReferenceTests G.degree := by
  intro x le co temp
  refine ⟨spans x le co temp,fun he => ?_⟩
  obtain ⟨_,d,_,_,act⟩ := L.temperedActions below early tests G.extension x le temp he
  exact ⟨d,act⟩
end Table

variable {L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W}
    {G H : Index (Quadratic W)} {P : StarPlace.{t,u} W}
    (pr : PrincipalReductionStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d,l})
    (ord : OrderedAubertStatement.{u,v,w,i,g,max g (t+1) r,o,a,l})

namespace GeometricData
variable {ψ : H.Param} {c : H.CoTempered ψ}
    (Y : GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} L ψ c P)

include pr ord

/-- At an overlap key or the target, the same exchanged tempered packet
supplies the two inputs to the virtual transfer calculations. -/
theorem cuts_of_component (ht : L.row.ComponentTemperedInput G) (le : H.degree ≤ G.degree) :
    let D := L.row.transfer H.extension
    let x := H.key ψ
    Y.U.Principal D x le_rfl c Y.Y.cuts ∧
      ∃ cl, Y.U.Endoscopic D x le_rfl c cl := by
  let D := L.row.transfer H.extension
  let x := H.key ψ
  let z := (Y.U.source x le_rfl c).swap
  obtain ⟨h₁,h₂,_⟩ := L.row.componentThrough G ht _ z.original le z.tempered
  have cut := pr L.row Y.U x le_rfl c Y.Y Y.principal Y.norm Y.jac Y.ind
  exact ⟨Y.U.principal_of_aubert D x le_rfl c Y.Y.transport.inputTrace Y.Y.cuts cut
      (Y.Y.principalKeys Y.haar Y.matching) h₁ (L.presents _ _),
    endoscopic_of_ordered (L := L.row) (x := x) ord starCatalog swapLabels
      Y.M Y.coord Y.U le_rfl c Y.ops.operators.models Y.signs.duality Y.endoscopy h₂⟩

theorem compare_component (ht : L.row.ComponentTemperedInput G) (le : H.degree ≤ G.degree) :
    Y.U.ComparisonAt (L.row.transfer H.extension) (H.key ψ) le_rfl c := by
  obtain ⟨hs,hv⟩ := Y.signs.star_virtual
  obtain ⟨hp,he⟩ := Y.cuts_of_component pr ord ht le
  exact ⟨hs _ _ _,hv _ _ _,⟨Y.Y.cuts,hp,Y.Y.normalized Y.U Y.detects⟩,he⟩

theorem of_component (ht : L.row.ComponentTemperedInput H) (assign : Y.U.Assigned) :
    Y.Conclusion := by
  let D := L.row.transfer H.extension
  let x := H.key ψ
  let z := (Y.U.source x le_rfl c).swap
  obtain ⟨hp,cl,he⟩ := Y.cuts_of_component pr ord ht le_rfl
  obtain ⟨hs,hv⟩ := Y.signs.star_virtual
  have hf := (L.row.componentThrough H ht _ z.original le_rfl z.tempered).2.2
  obtain ⟨pair,char,free⟩ := Y.U.at_key D (x := x) le_rfl c (L.presents _ _) hf assign hs hv hp
    (Y.Y.normalized Y.U Y.detects) he
  have point := (localIndex Y.ops.endpoint).2.2.2 (L.transfer H.extension) x
  exact ⟨pair,char,⟨char.1,point.1.mpr char.2.1,point.2.1.mpr char.2.2⟩,free,
    (Y.U.pointPrincipal_iff (L.transfer _) x le_rfl c Y.ops.endpoint hv Y.Y.cuts).mpr hp,
    cl,(Y.U.pointEndoscopic_iff (L.transfer _) x le_rfl c Y.ops.endpoint hv cl).mpr he⟩

end GeometricData

variable (L G P) (F : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree)
include pr ord

theorem overlap_component (geo : L.StageGeometry.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P F)
    (ht : L.row.ComponentTemperedInput G) (tests : (L.row.transfer G.extension).ReferenceTests G.degree) :
    (F G.extension).Overlap := by
  refine (F G.extension).overlap_of_reference _ (L.presents _) (L.row.componentThrough G ht _) ?_ tests
  have localComparison : ∀ K, K = G.extension → ∀ (x : Key K) h c, x.G.Tempered x.ψ →
      (F K).ComparisonAt (L.row.transfer K) x h c := by
    rintro K eq ⟨J,rfl,ψ⟩ le co tψ
    obtain ⟨Y,same⟩ := geo J eq le ψ co (.inr tψ)
    have cmp := Y.compare_component pr ord ht le
    rw [same] at cmp
    exact (F J.extension).comparison_of_through _ le le_rfl co cmp
  exact localComparison _ rfl

/-- Construct all co-tempered character identities on the extended system.
The initial row supplies the early steps, determinant tests and test spans. -/
theorem construct_component (R : ∀ K, ((F K).transfers (L.transfer K)).Operators)
    (geo : (L.extend F R).StageGeometry.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P (fun K => (F K).installed))
    {C : Comparisons W} (below : (L.row.componentClaims C).Below G) (early : L.row.ComponentEarly C G)
    (tests : L.row.TemperedGeneratorTests G) (spans : L.row.OverlapSpans G) :
    L.ConstructedCharacters G F R := by
  have ht := (L.extend_component G F R).mpr (L.row.componentBoundary C G below early).2.2
  have ref := L.row.referenceTests_of_letters G below early tests spans
  have overlap : (F G.extension).Overlap := by
    apply (F G.extension).overlap_of_installed
    apply (L.extend F R).overlap_component G P pr ord (fun K => (F K).installed) geo ht
    change (((F G.extension).transfers (L.transfer G.extension)).row).ReferenceTests G.degree
    rw [transfers_row]
    exact (F G.extension).reference_extension _ ref
  have assigned := (F G.extension).assigned_iff.mpr overlap
  obtain ⟨data,same⟩ := StageGeometry.target (L.extend F R) G P (fun K => (F K).installed) geo
  intro ψ c
  let Y := data ψ c
  have eq : Y.U = (F G.extension).installed := same ψ c
  have ha : Y.U.Assigned := eq.symm ▸ assigned
  obtain ⟨pair,char,point,free,hp,he⟩ := Y.of_component pr ord ht ha
  refine ⟨?_,char,point,free,⟨Y.Y.cuts,?_,?_⟩,?_,?_⟩
  · rw [← eq]
    exact pair
  · rw [← eq]
    exact hp
  · rw [← eq]
    exact Y.Y.normalized Y.U Y.detects
  · rw [← eq]
    exact he
  · intro s f hf t t' hm hm'
    exact (point.2.2 s f hf t hm).trans (point.2.2 s f hf t' hm').symm

end Langlands.Endoscopy.Classification.LocalSystem
