import Langlands.Stabilization.Local.WeightedReal.ScaledCentralizerGerm

/-! # Real height limits of induced centralizer families -/

noncomputable section

open Classical Filter Langlands.GMFamily Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted
open scoped Topology

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u

/-- The induced product before combining factors with the same restriction.
The spectral vector is projected to `L` while the base is evaluated on `a`. -/
def fineHeightProduct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a L : Submodule ℝ E) (T : Finset E) (ρ : E → E)
    (X : a) (P : Finset E) (Λ : StrongDual ℝ L) : ℂ :=
  ∏ δ ∈ centralizerPositive L T P,
    Complex.exp (((2 : ℝ)⁻¹ • Λ) (restrictedRoot L (ρ δ)) *
      (Complex.I * Real.log (expRootBase X (restrictedRoot a δ))))

/-- MW II.1.7(9)–(10) in the scaled chart of V.6.2(3), before the
comparison with representatives of the induced orbit. -/
def CentralizerLimitStatement {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a L : Submodule ℝ E) (T : Finset E) (ρ : E → E) : Prop :=
  IsRootSet R → IsLeviSpace R L → L ≤ a → RootsOnAmbientRays R a T →
  (∀ δ ∈ T, ∃ s : ℝ, ρ δ = s • δ) →
  let F := fun X : a => inducedFamily R L a (centralizerProduct a T ρ (expRootBase X))
  (∀ X, ∀ P ∈ parabolics R L, F X P = fineHeightProduct a L T ρ X P) ∧
  ∀ Y : L, Y ∈ regularHeights ((restrictedRoots L T).erase 0) →
    let z := restrictedRoot a Y.val
    let c := centralizerProduct L T ρ (expRootBase Y)
    (∀ P ∈ parabolics R L, ∀ Λ, F z P Λ = c P Λ ∧
      Tendsto (fun X => F X P Λ) (𝓝 z) (𝓝 (c P Λ))) ∧
    familyZeroValue R L (F z) = familyZeroValue R L c ∧
    Tendsto (fun X => familyZeroValue R L (F X)) (𝓝 z) (𝓝 (familyZeroValue R L c))

#check CentralizerLimitStatement

end Langlands.Stabilization.Local.WeightedReal.LogGerms
