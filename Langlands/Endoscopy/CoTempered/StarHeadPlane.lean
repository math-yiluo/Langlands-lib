import Langlands.Endoscopy.CoTempered.StarHeadPacket
import Langlands.Endoscopy.CoTempered.InitialTableLine

/-! # The split-plane packet at the interior of a length-three segment -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet GeneralLinear InitialTableLine
universe t v k i g r o w u

/-- An exponent-zero packet addition from the split group of degree zero
supplies the plane sum for an equivalent rank-one segment model. -/
def StarHeadPlaneStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} [DecidableEq W] {D : TableJacquetData B E W}
    (T : JacquetTable B W) (R : InitialTower.System D) (ρ : W) (x : TableOcc B),
    x.key.G = Index.splitEven 0 → D.rank ρ = 1 → D.ActualInduction ρ 1 (R.A ρ) →
    (∃ y, Addition T R ρ x y) →
    ∀ {n : ℕ} (Q : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (hn : n = D.rank ρ),
      Nonempty ((hn ▸ Q : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E)).representation.Equiv
        (D.seg ρ 1).representation) →
      (∀ j : (B.packet x.key).Occ, ∃ G L, D.levi G n x.code.1 = some L ∧
        (L.induced Q (atKey x j).code.2).IsAdmissible ∧
        (L.induced Q (atKey x j).code.2).HasFiniteLength) →
      StarHeadPacket.PlaneSum D T.L Q ρ x

end Langlands.Endoscopy.CoTempered
