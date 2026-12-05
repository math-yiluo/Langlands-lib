import Langlands.Shimura.Unitary.ClosedIrreducibleArchimedeanConstituentReduction
import Langlands.Shimura.Unitary.HarrisUnitaryKFiniteIrreducibilityProof

/-! # Uniqueness of the archimedean constituent in a closed irreducible summand -/

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

variable {E K A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {m : ℕ} (D : CentralSimpleUnitaryData E K A m)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution m Φ)

/-- Two irreducible archimedean occurrences in a closed irreducible summand of the
adelic `L²` representation are equivalent as `(𝔤, K)`-modules. -/
theorem closedIrreducibleArchimedeanConstituentUniqueness :
    D.ClosedIrreducibleArchimedeanConstituentUniquenessStatement C :=
  D.closedIrreducibleArchimedeanConstituentReduction C harrisUnitaryKFiniteIrreducibility

end Langlands.Shimura.CentralSimpleUnitaryData
