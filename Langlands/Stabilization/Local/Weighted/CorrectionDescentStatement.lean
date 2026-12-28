import Langlands.Stabilization.Local.Weighted.CorrectionLimit
import Langlands.Stabilization.Local.Weighted.DescentCoefficients

/-! # Levi descent of the correction product at zero -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.Weighted

open GMFamily Endoscopy.Weighted

universe v

/-- The coefficient descent calculation in the proof of the induction lemma
of MW II.1.7, for the root set of the ambient intermediate Levi. -/
def CorrectionDescentLaws : Prop :=
  ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a b : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    IsLeviSpace R b → b ≤ a → ∀ (ρ : a → a) (v : a → ℝ),
    (∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, ρ α = t • α) →
    let f := correctionFamily a ρ v
    familyZeroValue R b (inducedFamily R b a f) =
      ∑ L ∈ leviSpaces R a, (descentD (centralSpace R) a b L : ℂ) * leviCorrection R a L f

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.CorrectionDescentLaws
