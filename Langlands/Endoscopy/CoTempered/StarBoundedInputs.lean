import Langlands.Endoscopy.CoTempered.StarBounded

/-! # The induction hypotheses on a degree restriction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe u v w i g r o a

/-- The packet and tempered hypotheses restrict independently at every
upper bound containing the induction range. -/
def StarBoundedInputsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (N : ℕ), G.degree ≤ N →
    (L.PacketInput G → (StarBounded.cut N L).PacketInput G) ∧
    (L.TemperedInput G → (StarBounded.cut N L).TemperedInput G)

end Langlands.Endoscopy.CoTempered
