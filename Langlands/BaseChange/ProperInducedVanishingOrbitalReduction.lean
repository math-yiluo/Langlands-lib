import Langlands.BaseChange.ProperInducedTraceBridge
import Langlands.BaseChange.ProperInducedVanishingOrbitalStatement
import Langlands.BaseChange.TwoBlockTwistedOrbitalDescentStatement
import Langlands.BaseChange.LeviTwistedTemperedOrbitalDensity

/-! # Proper-induction vanishing from two-block descent and twisted tempered density

See `ProperInducedVanishingOrbitalReduction.md`.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.ProductLeviChamber

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v uW

set_option linter.style.haveILetI false in
/-- The proper-induction vanishing statement from pointwise two-block descent and twisted
tempered density on `GL_m(E)`. -/
theorem properInducedVanishingOrbital_of_descent_of_density
    (hDescent : TwoBlockTwistedOrbitalDescentStatement.{u, v})
    (density : TwistedTemperedOrbitalDensityStatement.{u, v, uW}) :
    ProperInducedVanishingOrbitalStatement.{u, v, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l r hE μ _ φ hφ δ hreg hell μδ _ _ νδ hνδ
  letI : FiniteDimensional F E := hE.1
  letI := LocalField.FiniteExtension.valuativeRel F E
  letI := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  letI : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
  haveI : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
  obtain ⟨k, hk, hkn, m, d, x, -, -, hmreg, hnorm, μHM, _, _, νM, hνM, -, hO⟩ :=
    exists_levi_twistedOrbitalIntegral_of_not_sigmaElliptic hDescent hE (Nat.succ_pos r) δ
      hreg hell μ μδ νδ hνδ φ
  rw [hO]
  let B := twoBlock (r + 1) k hk hkn
  have hB : 2 ≤ B.length := le_refl 2
  letI : MeasurableSpace (B.Levi E) := borel _
  haveI : BorelSpace (B.Levi E) := ⟨rfl⟩
  have hzero := leviTwistedTemperedOrbitalDensity density F E σ l (r + 1) hE B (orbitalDescentLeviHaar E B)
    (normalizedTwistedParabolicConstantTerm E B σ φ)
    (twistedDistribution_blockTensor_constantTerm_eq_zero hE B μ φ (hφ B hB)
      (orbitalDescentLeviHaar E B))
    d (fun i => ⟨m i, ⟨1, by rw [inv_one, one_mul, mul_one]; exact hnorm i⟩, hmreg i⟩) μHM νM hνM
  rw [hzero, mul_zero]

end Langlands.BaseChange
