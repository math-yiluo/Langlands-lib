import Langlands.Endoscopy.Classification.ComponentSystem
import Langlands.Endoscopy.CoTempered.ScalarReduction

/-! # Scalar action from compatible splittings and towers -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a l h f t k n m

/-- The scalar part of the co-tempered argument on a fixed local system,
conditional on the realization of the packets, towers and diagrams. -/
def ComponentScalarReductionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (ψ : G.Param) (_c : G.CoTempered ψ),
    let B := L.table G.extension
    let R := L.ops G.extension
    let x := G.key ψ
    ∀ U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l} B G.degree,
      L.PacketInput G → L.ComponentTemperedInput G →
      (∀ H : Index (Quadratic W), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
        (L.table H.extension).PairingBijection (H.key φ)) →
      U.Assigned → R.Compatible x →
      (∀ (p : B.Presentation x) (N : p.Counts), R.Realizes p N → ∀ S : R.Splitting p N,
        HasTower.{u,v,w,i,g,r,o,a,k,n,m} R p N S
          (DiagramStages.{u,v,w,i,g,r,o,a,l,h,f,t} R G U)) → R.Scalar x

end Langlands.Endoscopy.CoTempered
