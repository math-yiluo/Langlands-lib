import Langlands.Endoscopy.Parameter.LocalGL

namespace Langlands.Endoscopy.Parameter

universe u

/-- Interchanging Deligne and Arthur twice fixes every nonarchimedean A-class. -/
def SwapInvolutionStatement (W : Type u) [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] (N : ℕ) : Prop :=
  Function.Involutive (swapClass (W := W) (N := N))

end Langlands.Endoscopy.Parameter
