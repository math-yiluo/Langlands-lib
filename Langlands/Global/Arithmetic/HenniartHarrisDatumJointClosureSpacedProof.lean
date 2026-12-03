import Langlands.Global.Arithmetic.HenniartHarrisDatumJointClosureSpacedStatement
import Langlands.Global.Arithmetic.HenniartHarrisDatumExactStabilizerSpacedProof

/-! # Realization of a spaced datum with exact stabilizer over a joint closure -/

noncomputable section

universe uF uE uE' uL

namespace Langlands.Global

open LocalFactor.CommonClosure GeneralPosition

/-- Use a prescription at the auxiliary place that forces the exact stabilizer
over the Galois closure of `F'·T`. -/
theorem harrisDatumCharacterRealizationJointClosureSpaced :
    HarrisDatumCharacterRealizationJointClosureSpacedStatement.{uF, uE, uE', uL} := by
  intro p hp F F' T E E' L _ _ _ _ _ _ _ _ _ _ _ _ K₀ P Ps φ φs θ hconf e he χ₀
  obtain ⟨χs₀, hstab⟩ := exists_exactWeilStabilizerOver_of_unitAgreement F F' T
  obtain ⟨χ, χs, ξ, hdatum, hspaced, hχ, hχs⟩ :=
    exists_exactStabilizerSpacedDatum_of_unitAgreement F F' E E' L K₀ P Ps φ φs θ
      hconf e χ₀ χs₀ (fun χs h => (hstab e he χs h).hasExactWeilStabilizer F)
  exact ⟨χ, χs, ξ, hdatum, hspaced, hstab e he χs hχs, hχ⟩

end Langlands.Global
