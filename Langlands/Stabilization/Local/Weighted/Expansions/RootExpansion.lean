import Langlands.Stabilization.Local.Weighted.CorrectionLimit

/-! # Expanding the regular limit as a sum of Gram volumes -/

open Classical Langlands.GMFamily Langlands.Endoscopy.Weighted

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

/-- Expand the chamber number over all signed restricted roots. The weight for
one root includes the half in the spectral parameter of `correctionFamily`. -/
def RootExpansionStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ (q b : a → ℝ),
      let n := Module.finrank ℝ a - Module.finrank ℝ (centralSpace R)
      let T := (restrictedRoots a R).erase 0
      familyZeroValue R a (correctionFamily a (fun α => q α • α) b) =
        ∑ B ∈ T.powersetCard n, (gramVolume (fun α : B => (α : a)) : ℂ) *
          ∏ α ∈ B, ((q α * Real.log (b α) / 2 : ℝ) : ℂ)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RootExpansionStatement
