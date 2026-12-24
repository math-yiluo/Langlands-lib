import Langlands.Stabilization.Local.WeightedReal.ProjectedCorrection
import Langlands.Stabilization.Local.WeightedReal.RootComparison
import Langlands.Stabilization.Local.Weighted.TwistedCorrection

/-! # Logarithmic expansion with scaled centralizer roots -/

noncomputable section

open Classical Langlands.GMFamily Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : Finset E) (a L K : Submodule ℝ E) (T : Finset E)

/-- For each nonzero restricted centralizer root, select an ambient root on its ray. -/
def RootRayAssignment (v : L → L) (m : L → ℚ) : Prop :=
  ∀ β ∈ (restrictedRoots L T).erase 0, v β ∈ (restrictedRoots L R).erase 0 ∧
    0 < m β ∧ β = (m β : ℝ) • v β

/-- Collect the distinct restricted roots before taking the spectral limit.
`q` describes the projected pole vectors. The spectral half is applied later. -/
def rayLog (q : L → ℝ) (v : L → L) (m : L → ℚ) (H : regular R a) (α : L) : ℝ :=
  ∑ β ∈ (restrictedRoots L T).erase 0 with v β = α,
    q β * (m β : ℝ) * Real.log (expRootBase (L.orthogonalProjectionOnto H.val.val) β)

/-- The chamber value for the scaled centralizer roots, over the reals. -/
def centralizerLeviValue (ρ : E → E) (H : regular R a) : ℂ :=
  leviCorrection R L K (centralizerProduct L T ρ (expRootBase (L.orthogonalProjectionOnto H.val.val)))

/-- The ambient signed-root expansion after collecting the centralizer factors. -/
def rayGramSum (q : L → ℝ) (v : L → L) (m : L → ℚ) (H : regular R a) : ℂ :=
  let U := (restrictedRoots L (rootsAt R K)).erase 0
  ∑ B ∈ U.powersetCard (Module.finrank ℝ L - Module.finrank ℝ K),
    (gramVolume (fun α : B => (α : L)) : ℂ) *
      ∏ α ∈ B, ((rayLog R a L T q v m H α / 2 : ℝ) : ℂ)

/-- MW V.6.2(4) with the positive rational rays of II.1.9(3). Distinct
restricted roots may contribute several different logarithms on one ray. -/
def CentralizerGermStatement {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a L : Submodule ℝ E) (T : Finset E) : Prop :=
  IsRootSet R → IsLeviSpace R a → L ∈ leviSpaces R a →
  (∀ β ∈ (restrictedRoots L T).erase 0, ∃ α ∈ (restrictedRoots L R).erase 0,
    ∃ r : ℚ, 0 < r ∧ β = (r : ℝ) • α) →
  (∃ v m, RootRayAssignment R L T v m) ∧
  ∀ ρ : E → E, (∀ δ ∈ T, ∃ s : ℝ, ρ δ = s • δ) →
    (∃ q : L → ℝ, ∀ β, projectedRho L T ρ β = q β • β) ∧
    ∀ q : L → ℝ, (∀ β, projectedRho L T ρ β = q β • β) →
    ∀ v m, RootRayAssignment R L T v m →
      (∀ H : regular R a, L.orthogonalProjectionOnto H.val.val ∈
        regularHeights ((restrictedRoots L T).erase 0)) ∧
      (∀ α, (fun H => (rayLog R a L T q v m H α : ℂ)) ∈ logFunctions R a) ∧
      centralizerLeviValue R a L L T ρ = 1 ∧
      ∀ K ∈ leviSpaces R a, K ≤ L →
        centralizerLeviValue R a L K T ρ = rayGramSum R a L K T q v m ∧
        centralizerLeviValue R a L K T ρ ∈ logFunctions R a

#check CentralizerGermStatement

end Langlands.Stabilization.Local.WeightedReal.LogGerms
