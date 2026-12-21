import Langlands.Endoscopy.Classification.StandardDegree

/-! # A parameter fixed by the swap at every classical index -/

namespace Langlands.Endoscopy.Classification
open Parameter
universe u

/-- Every index admits a tempered parameter fixed by interchanging the two
special linear factors. This gives a co-tempered key even in degree zero. -/
def IndexParameterStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (G : Index (Quadratic W)),
    ∃ ψ : G.Param, G.Tempered ψ ∧ swapClass ψ.val = ψ.val

end Langlands.Endoscopy.Classification
