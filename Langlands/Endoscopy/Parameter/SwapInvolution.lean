import Langlands.Endoscopy.Parameter.SwapInvolutionStatement

namespace Langlands.Endoscopy.Parameter

universe u

/-- Exchanging the Deligne and Arthur factors twice fixes every nonarchimedean A-class. -/
theorem swapInvolution (W : Type u) [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] (N : ℕ) : SwapInvolutionStatement W N := by
  intro c
  induction c using Quotient.inductionOn with
  | _ ψ => rfl

end Langlands.Endoscopy.Parameter
