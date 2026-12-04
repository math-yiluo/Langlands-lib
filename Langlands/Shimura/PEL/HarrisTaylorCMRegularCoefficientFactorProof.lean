import Langlands.Shimura.PEL.HarrisTaylorCMRegularCoefficientFactorStatement
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientConstituent
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientHighestWeight
import Langlands.Shimura.Unitary.HarrisDifferentialCovarianceProof
import Langlands.Shimura.Coefficients.IrreducibleAlgebraicFinite

/-! # The regular distinguished factor of the Harris coefficient -/

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Archimedean
open scoped TensorProduct

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- The irreducible coefficient factor has regular highest weight and separates vectors, for a
finite-dimensional coefficient. -/
theorem cmHarrisRegularCoefficientFactor_of_finite :
    CMHarrisRegularCoefficientFactorStatement D C ρ := by
  classical
  intro hρ hreg _ σ hσ
  refine ⟨fun k X w => harrisDifferentialCovariance n C.distinguished
    (cmHarrisRealCoefficientRep D C ρ) σ hσ k X w, ?_⟩
  obtain ⟨Fc, _, _, _, σF, hirr, hsep⟩ := exists_cmHarrisCoefficientLieFactor D C ρ hρ σ hσ
  obtain ⟨w, hw, μ, hμ, hupper, hdiag⟩ := hasRegularHighestWeight_cmHarrisRestriction D C ρ hreg σ hσ
  obtain ⟨T, hTw, hT⟩ := hsep w hw
  refine ⟨Fc, inferInstance, inferInstance, inferInstance, σF, hirr, ?_, hsep⟩
  refine ⟨T w, hTw, μ, hμ, ?_, ?_⟩
  · intro Y hY
    rw [← hT Y w]
    have he : σ (harrisDistinguishedLie C.distinguished Y) w = 0 := hupper Y hY
    rw [he, map_zero]
  · intro Y hY
    rw [← hT Y w]
    exact (congrArg T (hdiag Y hY)).trans (map_smul T _ _)

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] [Module.Finite K W] in
/-- The irreducible coefficient factor has regular highest weight and separates vectors.

The statement does not assume that `W` is finite-dimensional. It follows from the
absolute irreducibility hypothesis by `AlgebraicRepresentation.finite_of_isIrreducible`, which
uses that `K ⊗_ℚ A` is finite over `K`: there is only one ring map `ℚ → A`, and `A` is finite
over `ℚ` since it is finite over the number field `F`. -/
theorem cmHarrisRegularCoefficientFactor : CMHarrisRegularCoefficientFactorStatement D C ρ := by
  intro hρ
  have : IsScalarTower ℚ F A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Module.Finite F A := D.finite
  have : Module.Finite ℚ A := Module.Finite.trans F A
  have : Module.Finite K W :=
    Langlands.Shimura.AlgebraInvolution.AlgebraicRepresentation.finite_of_isIrreducible ρ
      (AlgebraicClosure K) hρ
  exact cmHarrisRegularCoefficientFactor_of_finite D C ρ hρ

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
