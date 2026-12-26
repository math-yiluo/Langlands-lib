import Langlands.Stabilization.Local.WeightedReal.ScaledCentralizerGerm
import Langlands.Stabilization.Local.WeightedReal.GermLevi

/-! # Levi compatibility of the inverse row for the real centralizer products -/

noncomputable section

open Classical Langlands.GMFamily Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u v

/-- Restrict the ambient and centralizer roots simultaneously to the Levi of
split space `K`. This computes the same factors and inverse coefficients as
restriction of the ambient calculation to the Levi interval in MW V.6.2(4). -/
def CentralizerLeviStatement {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) (T : Finset E) (ρ : E → E) : Prop :=
  IsRootSet R → IsLeviSpace R a → RootsOnAmbientRays R a T →
  (∀ δ ∈ T, ∃ s : ℝ, ρ δ = s • δ) →
  (∃ r, IsCentralizerTable R a T ρ r ∧ ∀ L ∈ leviSpaces R a, r L L = 1) ∧
  ∀ K ∈ leviSpaces R a, let U := rootsAt R K
    let V := rootsAt T K
    (∀ L ∈ leviSpaces U a, RootsOnAmbientRays U L V) ∧
    (∀ L ∈ leviSpaces U a, ∀ J ∈ leviSpaces U a, J ≤ L →
      ∀ P ∈ parabolics (rootsAt R J) L, ∀ b : L → ℝ,
        centralizerProduct L V ρ b P = centralizerProduct L T ρ b P) ∧
    (∃ s, IsCentralizerTable U a V ρ s ∧ ∀ L ∈ leviSpaces U a, s L L = 1) ∧
    ∀ r s, IsCentralizerTable R a T ρ r → IsCentralizerTable U a V ρ s →
      LeviRowCompatibility.{u,v} R U a K r s

#check CentralizerLeviStatement

end Langlands.Stabilization.Local.WeightedReal.LogGerms
