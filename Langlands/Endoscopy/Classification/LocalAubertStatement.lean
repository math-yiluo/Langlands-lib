import Langlands.Endoscopy.Classification.LocalAubert

/-! # Application of the two virtual transfer identities to the same packet -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open PacketTable.AubertFamily

universe u v w i g r o a l

/-- Conditional form of the calculation in AGIKMS §5.4, with a common assignment
of the ambient and both endoscopic packets and fixed virtual distributions. -/
def LocalAubertStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (ψ : G.Param) (c : G.CoTempered ψ),
    let B := L.table G.extension
    let D := L.transfer G.extension
    let x := G.key ψ
    ∀ (U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l} B G.degree) (T : Twisted D x)
      (closed : Closed (n := G.degree) D x),
      L.TemperedInput G → U.Assigned → U.Star → U.Virtual →
      U.Principal D x le_rfl c T → U.Normalized D x T → U.Endoscopic D x le_rfl c closed →
      (U.source x le_rfl c).Prescribed U.J ∧
        L.Character G ψ ∧ (B.packet x).MultiplicityFree

end Langlands.Endoscopy.Classification
