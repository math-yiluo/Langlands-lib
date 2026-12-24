import Langlands.Endoscopy.Classification.ComponentSystem
import Langlands.Endoscopy.CoTempered.SwapGeometry

/-! # Realized splittings from swapped presentations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a l h t

set_option maxHeartbeats 1600000 in
/-- The same images give the packet splitting at every rank and supply the
comparison on a maximal stage, for the given realized counting data. -/
def ComponentSwapGeometryStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)), L.PacketInput G → L.ComponentTemperedInput G →
    (∀ H : Index (Quadratic W), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
      (L.table H.extension).PairingBijection (H.key φ)) →
    ∀ {K : Option (Quadratic W)} (U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l}
      (L.table K) G.degree), U.Assigned →
    ∀ (x : Key K) (hx : x.G.degree ≤ G.degree) (c : x.G.CoTempered x.ψ),
      (x.G = G ∨ x.G.degree < G.degree) →
      let R := L.ops K
      ((L.table K).packet x).MultiplicityFree ∧
      ((∀ p, Nonempty (SwapGeometry R U hx c p)) → R.Compatible x) ∧
      ∀ (p : (L.table K).Presentation x) (N : p.Counts) (S : R.Splitting p N),
        p.t = 1 → R.Realizes p N → ∀ Z : SwapGeometry R U hx c p,
        SwapGeometry.Reflection.{u,v,w,i,g,r,o,a,l,h} Z → HasStarTests.{t,g,r,i,o,u,v,w,a} R p N →
        DiagramStages.{u,v,w,i,g,r,o,a,l,h,i,t} R G U p N S

end Langlands.Endoscopy.CoTempered
