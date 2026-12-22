import Langlands.Endoscopy.CoTempered.StarBounded
import Langlands.Endoscopy.CoTempered.LocalHalving

/-! # Character identities and distinguished summands within a degree bound -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe u v w i g r o a

/-- For each realization and splitting of each one-factor presentation, the
flip acts by the required scalar on a summand over each residual occurrence. -/
def StarDistinguishedAt {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) {K : Option (Quadratic W)} (x : Key K) : Prop :=
  ∀ p : (L.table K).Presentation x, p.t = 1 → ∀ C, (L.ops K).Realizes p C →
    ∀ S : (L.ops K).Splitting p C, (L.ops K).Distinguished p C S

/-- Pass the character identity into the bounded table and bring the
one-summand test back to the original assignment. -/
def StarBoundedDistinguishedStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (N : ℕ) {K : Option (Quadratic W)} (x : Key K), x.G.degree ≤ N →
    ((L.transfer K).ECR2 x → ((StarBounded.cut N L).transfer K).ECR2 x) ∧
    (StarDistinguishedAt (StarBounded.cut N L) x → StarDistinguishedAt L x)

end Langlands.Endoscopy.CoTempered
