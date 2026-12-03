import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.Reductive.FiniteProducts
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.Shimura.Unitary.ComplexUnitaryComparison

/-! # Connected reductivity of the rational unitary group -/

noncomputable section

open AlgebraicGeometry

namespace Langlands.Shimura.CentralSimpleUnitaryData

open _root_.Algebra Langlands.GroupScheme

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}

/-- The rational unitary group of the Harris datum is connected reductive. -/
theorem rationalUnitaryGroupScheme_isConnectedReductive
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) :
    IsConnectedReductive D.rationalUnitaryGroupScheme := by
  have hsplit : IsConnectedReductive D.complexSplitUnitaryGroupScheme :=
    isConnectedReductive_pi_of_isAlgClosed _ fun _ => isConnectedReductive_generalLinear ℂ (Fin n)
  exact IsConnectedReductive.of_fieldExtension (K := ℂ)
    (hsplit.of_iso (D.directComplexUnitaryGroupSchemeIso C))

end Langlands.Shimura.CentralSimpleUnitaryData
