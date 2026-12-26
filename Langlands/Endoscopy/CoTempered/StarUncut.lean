import Langlands.Endoscopy.CoTempered.StarBounded
import Langlands.Endoscopy.CoTempered.StarSummand

/-! # Restoring the scalar tests to the original packet table -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe u t v k i g r o a

/-- Every realized one-block count has a marked summand with a scalar test
above each inducing occurrence. -/
def StarTestsAt {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,r,o,a} V) {K : Option (Quadratic V)} (x : Key K) : Prop :=
  ∀ p : (L.table K).Presentation x, p.t = 1 → ∀ C, (L.ops K).Realizes p C →
    HasStarTests.{u,g,r,i,o,t,v,k,a} (L.ops K) p C

/-- The selected standard, gamma equation and specialized diagram can all be
read on the original table when the ambient key lies in the degree range. -/
def StarUncutStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (N : ℕ) {K : Option (Quadratic V)} (x : Key K), x.G.degree ≤ N →
    StarTestsAt.{u} (StarBounded.cut N L) x → StarTestsAt.{u} L x

end Langlands.Endoscopy.CoTempered
