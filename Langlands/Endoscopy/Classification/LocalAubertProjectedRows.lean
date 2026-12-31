import Langlands.Endoscopy.Classification.LocalAubertOrbitalRange
import Langlands.Endoscopy.Classification.LocalAubertTwistProjection
import Langlands.Endoscopy.Classification.LocalReferenceProducts

/-! Co-tempered character relations from projected orbital rows at the top degree. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalSystem
open Langlands.Weil.Local Tempered Tempered.InducedLabels CoTempered PacketTable
open PacketTable.AubertFamily PacketTable.Orbital
open scoped Classical PadicField.CanonicalLocalField
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v w i r o a l b m d h f j k n z y s t q e₀ j₀ z₀ b₀ l₀ g₁ g₂ g₃
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F))
    (G : Index (Quadratic (localWeilGroup F))) (P : StarPlace.{u,u} (localWeilGroup F))
    (U : ∀ K, (L.table K).AubertFamily.{u,v,w,i,u,max (u+1) r,o,l} G.degree)

private local instance : CharZero P.F.Carrier :=
  Algebra.charZero_of_charZero (Padic P.p) P.F.Carrier

/-- One geometric witness per co-tempered parameter at the target. For a
change of choices the extra rows at the swapped key are orbital projections. -/
def ProjectedTarget : Prop :=
  let B := L.table G.extension
  let V := L.transfer G.extension
  ∃ (D : B.Transfers.{u,v,w,i,u,max (u+1) r,o,a}) (A : Atlas P.F.Carrier D)
    (e : V = A.table), ∀ ψ, ∀ c : G.CoTempered ψ,
      (∀ s (q : B.Choice D.transfer (G.key ψ) s), A.Covers q) ∧
      ∃ H : GeometricData.{u,v,w,i,u,r,o,a,u,l,b,m,d} L ψ c P,
        H.U = U G.extension ∧
        let x := G.key ψ
        let z := (H.U.source x le_rfl c).swap
        ∀ s (q : B.Choice V.transfer x s), q ≠ V.choice x s →
          ∃ j, j x s = q ∧ OrderedData (V.vary j).row H.M H.ops.operators.models z ∧
            ∀ t, j z.original t ≠ V.choice z.original t →
              ∃ C : Charts P.F.Carrier D (A.lower (e ▸ j z.original t)), C.atlas = A ∧
                Nonempty (A.TwistProjection.{u,v,w,i,u,max (u+1) r,o,a,g₁,u,g₂,g₃} C)

/-- The remaining overlap geometry is required only off the target index. -/
structure ProjectedRows : Prop where
  pairings : StarTablePairings L.row G
  generators : GeneratorSupplements.{u,u,v,w,i,u,max (u+1) r,o,a,y,s,t,q,u,u} L.row G
  products : L.row.OverlapProducts.{u,v,w,i,u,max (u+1) r,o,a,g₂,g₂,g₃} G
  target : L.ProjectedTarget.{u,v,w,i,r,o,a,l,b,m,d,g₁,g₂,g₃} F G P U
  other : ∀ H : Index (Quadratic (localWeilGroup F)), H ≠ G → H.extension = G.extension →
    ∀ (le : H.degree ≤ G.degree) (ψ : H.Param) (c : H.CoTempered ψ), H.Tempered ψ →
      ∃ Y : GeometricData.{u,v,w,i,u,r,o,a,u,l,b,m,d} L ψ c P,
        Y.U = (U H.extension).through le
  outside : (U G.extension).AssignedOutside
  towers : L.row.CoTowers.{u,v,w,i,u,max (u+1) r,o,a,l,h,f,j,k,n,z} G (U G.extension)

variable {F L G P U}

theorem ProjectedTarget.links
    (data : L.ProjectedTarget.{u,v,w,i,r,o,a,l,b,m,d,g₁,g₂,g₃} F G P U) :
    L.LinkedTwists.{u,v,w,i,u,r,o,a,u,l,b,m,d} G P U := by
  obtain ⟨D,A,e,all⟩ := data
  refine ⟨D,A,e,?_⟩
  intro ψ c
  obtain ⟨hc,H,hu,systems⟩ := all ψ c
  refine ⟨hc,H,hu,?_⟩
  intro s q ne
  obtain ⟨j,hj,cuts,extra⟩ := systems s q ne
  refine ⟨j,hj,cuts,?_⟩
  intro t h
  obtain ⟨C,same,⟨proj⟩⟩ := extra t h
  exact ⟨C,same,proj.linked⟩

variable (data : L.ProjectedRows.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,g₁,g₂,g₃} F G P U)
include data in
theorem ProjectedRows.orbitalRows (C : Comparisons (localWeilGroup F))
    (temp : (L.row.componentClaims C).Hypothesis511 G) :
    L.PadicOrbitalRows.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q} F G P U := by
  have ht := (L.row.componentHypothesis511_iff C G).mp temp
  have links := data.target.links
  refine ⟨data.pairings,data.generators,L.row.overlapSpans_of_products G data.products,?_,
    data.outside,data.towers,L.componentTwists_of_links G P U ht links⟩
  intro H ext le ψ co use
  by_cases eq : H = G
  · subst H
    obtain ⟨_,_,_,all⟩ := links
    obtain ⟨_,Y,same,_⟩ := all ψ co
    exact ⟨Y,same⟩
  exact data.other H eq ext le ψ co (use.resolve_left eq)

variable {C : Comparisons (localWeilGroup F)}
    {row : TablePlace.{u,v,w,i,u,max (u+1) r,o,a} → Prop → Prop}
    (rules : PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q} row)
    (inputs : L.BeforeCo.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,e₀,j₀,z₀,b₀,l₀} F C G row)

include rules inputs in
theorem PadicCoPrinciples.projectedAtTop
    (aux : let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
           let A := L.row.componentClaims D
           A.Below G → A.Hypothesis1104 G → A.Hypothesis511 G →
           ∃ (P : StarPlace.{u,u} (localWeilGroup F))
             (U : ∀ K, (L.table K).AubertFamily.{u,v,w,i,u,max (u+1) r,o,l} G.degree),
             L.ProjectedRows.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,g₁,g₂,g₃} F G P U) :
    let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
    let A := L.row.componentClaims D
    A.Below G ∧ C.restricted G ∧ A.LeviPackets G ∧
      ∃ (P : StarPlace.{u,u} (localWeilGroup F))
        (U : ∀ K, (L.table K).AubertFamily.{u,v,w,i,u,max (u+1) r,o,l} G.degree),
        L.PadicOrbitalStage.{u,v,w,i,r,o,a,l,b,m,d} F G P U D := by
  apply rules.orbitalAtTop inputs
  intro D A below packet temp
  obtain ⟨P,U,h⟩ := aux below packet temp
  exact ⟨P,U,h.orbitalRows D temp⟩

end Langlands.Endoscopy.Classification.LocalSystem
