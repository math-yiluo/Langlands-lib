import Langlands.Endoscopy.CoTempered.PacketStage
import Langlands.Endoscopy.Classification.LocalSystem

/-! # Scalar action at parameters covered by the prior local relations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates
universe u v w i g r o a

/-- On a smaller group or for a tempered parameter on the original group,
all words act by the prescribed scalars on every realized presentation. -/
def StarPriorActionsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)), L.PacketInput G →
    ∀ {K : Option (Quadratic W)} (x : Key K),
      (x.G.degree < G.degree ∨ (x.G = G ∧ x.G.Tempered x.ψ)) →
      ((L.table K).packet x).MultiplicityFree →
      ∀ p : (L.table K).Presentation x, Normalized (L.ops K) p →
      ∀ N, (L.ops K).Realizes p N → (L.ops K).Acts p N

end Langlands.Endoscopy.CoTempered
