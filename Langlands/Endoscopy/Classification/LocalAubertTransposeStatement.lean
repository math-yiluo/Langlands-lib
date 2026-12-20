import Langlands.Endoscopy.Classification.LocalAubertTranspose

/-! # Transporting the tempered identities to virtual characters -/

namespace Langlands.Endoscopy.Classification
open PacketTable.AubertFamily
universe u v w i g r o a l

/-- Only the character relations at the original tempered parameter are needed. -/
def LocalAubertTransposeStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (ψ : G.Param) (c : G.CoTempered ψ),
    let B := L.table G.extension
    let D := L.transfer G.extension
    let x := G.key ψ
    ∀ (U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l} B G.degree) (T : Twisted D x)
      (cl : Closed (n := G.degree) D x),
      L.Character G (U.source x le_rfl c).swap.φ →
      (U.PrincipalTranspose D x le_rfl c T → U.Principal D x le_rfl c T) ∧
      (U.EndoscopicTranspose D x le_rfl c cl → U.Endoscopic D x le_rfl c cl)

end Langlands.Endoscopy.Classification
