import Langlands.Stabilization.Local.Weighted.CorrectionLimit

/-! # The inverse correction matrix in MW II.3.2(4) -/

open Classical Langlands.GMFamily Langlands.Endoscopy.Weighted

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

/-- The signed row of the correction matrix multiplied by the column of the
induced corrections gives the diagonal indicator of the Levi interval. -/
def InversionStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ (ρ : a → a) (b : a → ℝ),
      (∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, ρ α = t • α) →
      let r := correctionFamily a ρ b
      ∑ L ∈ leviSpaces R a, (-1 : ℂ) ^ (Module.finrank ℝ a - Module.finrank ℝ L) *
        leviCorrection R a L r * familyZeroValue R L (inducedFamily R L a r) =
          if a = centralSpace R then 1 else 0

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.InversionStatement
