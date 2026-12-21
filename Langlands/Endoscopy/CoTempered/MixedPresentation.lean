import Langlands.Endoscopy.CoTempered.GoodPartKeys
import Langlands.Endoscopy.Parameter.BlockConjugacy

/-! # One-block presentations after replacement of good blocks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
open scoped Classical
universe t v k i g r o

/-- Replace the good residual parameter and carry a self-dual GL block of the
same dimension to the new rank. The GL block can have either type. -/
def MixedPresentationStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    (B : PacketTable.{t,v,k,i,g,r,o} K), StandardRange B →
    ∀ {x : Key K} (p : B.Presentation x), p.t = 1 → ∀ (j : Fin p.t)
      (L : Multiset B.C.Block) (b : B.C.Block) (m : ℕ),
    (∀ a ∈ L, B.C.goodType (B.P p.residual).group a) →
    (K = none → B.C.det L = B.C.det (B.P p.residual).blocks) →
    p.residual.G.degree = B.C.dimension L + 2 * m →
    B.C.dualConj b = b → B.C.dim b = B.C.dim (p.gl j) →
    (B.C.dimension L = 0 → B.C.dim b ≠ 1) →
    ∃ (y : Key K) (q : B.Presentation y), q.t = 1 ∧ (∀ j, q.gl j = b) ∧
      RankChange x.G y.G ∧ RankChange p.residual.G q.residual.G ∧
      x.G.degree = y.G.degree + 2 * m ∧ p.residual.G.degree = q.residual.G.degree + 2 * m ∧
      (B.P q.residual).blocks = L ∧ (B.P q.residual).bad = 0 ∧ (B.P y).blocks = L + {b} + {b}

#check MixedPresentationStatement
end Langlands.Endoscopy.CoTempered
