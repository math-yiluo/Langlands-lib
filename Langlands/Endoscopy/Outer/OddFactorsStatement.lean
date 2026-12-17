import Langlands.Endoscopy.Classification.LocalPackets

/-! # The two symplectic factors of an outer even orthogonal comparison -/

namespace Langlands.Endoscopy.Outer
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a

/-- The ordered ranks are half the corresponding standard degrees rounded
 down. Both factors have strictly smaller degree and trivial Arthur element. -/
def OddFactorsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) (s : A (B.P x).I),
    B.C.kind (B.P x).group = .evenO → B.Presents x → x.G.Tempered x.ψ →
    s ∉ (B.P x).family.plus →
    let p := (D.choice x s).pos.key
    let q := (D.choice x s).neg.key
    let E := D.E x s
    ∃ a b : ℕ, x.G.degree = 2 * (a + b + 1) ∧
      p.G = .sp a ∧ q.G = .sp b ∧
      B.C.dimension ((B.P x).plus s) = 2 * a + 1 ∧
      B.C.dimension ((B.P x).minus s) = 2 * b + 1 ∧
      p.G.Smaller x.G ∧ q.G.Smaller x.G ∧
      B.C.kind E.split.pos.param.group = .symplectic ∧
      B.C.kind E.split.neg.param.group = .symplectic ∧
      (B.P x).sArthur = 0 ∧ E.split.pos.param.sArthur = 0 ∧ E.split.neg.param.sArthur = 0 ∧
      (B.Presents p → p.G.Tempered p.ψ) ∧ (B.Presents q → q.G.Tempered q.ψ)

end Langlands.Endoscopy.Outer
