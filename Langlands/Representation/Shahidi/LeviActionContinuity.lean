import Langlands.HarmonicAnalysis.ActionStableIntegralCalculus
import Langlands.Representation.Shahidi.LeviJacquetIntegral
import Langlands.Group.GL.UpperUnipotent

/-! # The upper unipotent Levi action on rectangular matrices

Joint continuity of the Library action `(u₁, u₂) • a = u₁ a u₂⁻¹` of
`upperUnipotent r R × upperUnipotent c R` on `Matrix (Fin r) (Fin c) R`. -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory

/-- The Levi action is jointly continuous. -/
instance leviUnipotent_continuousSMul (r c : ℕ) (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] :
    ContinuousSMul (upperUnipotent r R × upperUnipotent c R) (Matrix (Fin r) (Fin c) R) := by
  refine ⟨?_⟩
  have h₁ : Continuous fun u : upperUnipotent r R × upperUnipotent c R =>
      ((u.1 : GeneralLinear r R) : Matrix (Fin r) (Fin r) R) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)
  have h₂ : Continuous fun u : upperUnipotent r R × upperUnipotent c R =>
      (((u.2⁻¹ : upperUnipotent c R) : GeneralLinear c R) : Matrix (Fin c) (Fin c) R) :=
    Units.continuous_val.comp (continuous_subtype_val.comp (continuous_inv.comp continuous_snd))
  exact ((h₁.comp continuous_fst).matrix_mul continuous_snd).matrix_mul (h₂.comp continuous_fst)

end Langlands.Shahidi
