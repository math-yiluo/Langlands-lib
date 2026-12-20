import Langlands.Endoscopy.CoTempered.GoodPart

/-! # Smaller standard parameters and one-block presentations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- Decreasing the standard degree by an even number within a family preserves
the form sign, including the unitary sign. -/
structure RankChange (G H : Index (Quadratic W)) : Prop where
  same : G.SameFamily H
  degree : ∃ m, G.degree = H.degree + 2 * m

/-- The standard multiset classification in a common catalog. `G` has the
type and determinant specified by the reference parameter `x`. The summands
`L` admit the required sign, and the pairs from `J` are hyperbolic. -/
structure StandardRange : Prop where
  dualDim : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b
  emptyDet : K = none → B.C.det 0 = 1
  pairDet : K = none → ∀ L J, B.C.det (L + J + J.map B.C.dualConj) = B.C.det L
  discriminant : ∀ (x : Key K) n η h, x.G = .evenO n η h →
    B.C.det (B.P x).blocks = 1 → η = none
  sign : ∀ x y : Key K, RankChange x.G y.G → ∀ b,
    B.C.goodType (B.P x).group b ↔ B.C.goodType (B.P y).group b
  range : ∀ (x : Key K) (G : Index (Quadratic W)), RankChange x.G G →
    ∀ L J : Multiset B.C.Block, (∀ b ∈ L, B.C.goodType (B.P x).group b) →
    B.C.dimension (L + J + J.map B.C.dualConj) = G.degree →
    (K = none → B.C.det (L + J + J.map B.C.dualConj) = B.C.det (B.P x).blocks) →
    ∃ y : Key K, y.G = G ∧ (B.P y).blocks = L + J + J.map B.C.dualConj

/-- Select both smaller keys before choosing a parabolic. Only the residual
input is reduced to good parity. The split plane is separated out because the
Levi convention excludes a one-dimensional GL block beside split rank zero. -/
def GoodPartKeysStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K), StandardRange B →
    ∀ {x : Key K} (p : B.Presentation x), p.t = 1 → ∀ j : Fin p.t,
      ∃ u y : Key K, RankChange p.residual.G u.G ∧ RankChange x.G y.G ∧
        u.G.degree ≤ p.residual.G.degree ∧ y.G.degree ≤ x.G.degree ∧
        (B.P u).blocks = Finset.univ.val.map (B.P p.residual).block ∧
        (B.P u).bad = 0 ∧
        (B.P y).blocks = (B.P u).blocks + {p.gl j} + {B.C.dualConj (p.gl j)} ∧
        DeletesBad B p.residual u ∧ DeletesBad B x y ∧
        ((u.G = Index.splitEven 0 ∧ y.G = Index.splitEven 1 ∧
          B.C.lDim (p.gl j) = 1 ∧ B.C.arthurDim (p.gl j) = 1) ∨
          ∃ q : B.Presentation y, q.residual = u ∧ GoodPart p q)

end Langlands.Endoscopy.CoTempered
