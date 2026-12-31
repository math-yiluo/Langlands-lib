import Langlands.Endoscopy.CoTempered.StarBoundedDistinguished
import Langlands.Endoscopy.CoTempered.PacketCharts

/-! # Restricting distinguished tests to new parameters on the ambient group -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates
universe u v w i g r o a

/-- For a co-tempered key in range, only a non-tempered parameter on the
original group needs an independent distinguished test. -/
def StarPriorDistinguishedStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)), L.PacketInput G →
    ∀ {K : Option (Quadratic W)} (x : Key K), InRange G x →
      ((L.table K).packet x).MultiplicityFree →
      (∀ p : (L.table K).Presentation x, p.t = 1 → Normalized (L.ops K) p) →
      (x.G = G → ¬ x.G.Tempered x.ψ → StarDistinguishedAt L x) →
      StarDistinguishedAt L x

end Langlands.Endoscopy.CoTempered
