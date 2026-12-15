import Langlands.Endoscopy.Parameter.LocalGL

namespace Langlands.Endoscopy.Parameter

universe u

/-- Validity and independence of the representative for the associated L-parameter. -/
def AssociatedLStatement (k : LocalKind) (W : Type u) [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] (N : ℕ) (ν : WeilNorm W) : Prop :=
  ∃! f : AClass k W N → LClass k W N, RealizesAssociated ν f

end Langlands.Endoscopy.Parameter
