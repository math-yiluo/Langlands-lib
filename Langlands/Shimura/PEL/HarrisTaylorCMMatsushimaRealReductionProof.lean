import Langlands.Representation.Archimedean.SpecialUnitaryEqualCasimirCoboundariesProof
import Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaRealReductionAssembly
import Langlands.Shimura.PEL.HarrisTaylorCMRegularCoefficientFactorProof
import Langlands.Shimura.Unitary.HarrisDistinguishedCasimirProof
import Langlands.Shimura.Unitary.HarrisDistinguishedModuleProjectionProof

/-! # Reduction of the Harris cohomology to the distinguished special unitary factor -/

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Archimedean

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F]
  -- The rank condition is written out so that this binder is the one of the statement.
  [@IsQuadraticExtension E F _
    (@commRing_strongRankCondition E (@Field.toCommRing E ‹_›)
      (@EuclideanDomain.toNontrivial E (@Field.toEuclideanDomain E ‹_›))) _ _]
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
/-- A nonzero Harris group-relative class gives nonzero relative Lie algebra cohomology
on the distinguished special unitary factor with regular irreducible coefficients, for a
finite-dimensional coefficient. -/
theorem cmHarrisMatsushimaRealReduction_of_finite :
    CMHarrisMatsushimaRealReductionStatement D C ρ :=
  cmHarrisMatsushimaRealReduction_of_factor_inputs D C ρ harrisDistinguishedCasimir
    specialUnitaryEqualCasimirCoboundaries harrisDistinguishedModuleProjection
    (cmHarrisRegularCoefficientFactor_of_finite D C ρ)

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] [Module.Finite K W] in
/-- A nonzero Harris group-relative class gives nonzero relative Lie algebra cohomology
on the distinguished special unitary factor with regular irreducible coefficients.

The statement does not assume that `W` is finite-dimensional. It follows from the
absolute irreducibility hypothesis by `AlgebraicRepresentation.finite_of_isIrreducible`, which
uses that `K ⊗_ℚ A` is finite over `K`: there is only one ring map `ℚ → A`, and `A` is finite
over `ℚ` since it is finite over the number field `F`. -/
theorem cmHarrisMatsushimaRealReduction : CMHarrisMatsushimaRealReductionStatement D C ρ := by
  intro hn hρ
  have : IsScalarTower ℚ F A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Module.Finite F A := D.finite
  have : Module.Finite ℚ A := Module.Finite.trans F A
  have : Module.Finite K W :=
    Langlands.Shimura.AlgebraInvolution.AlgebraicRepresentation.finite_of_isIrreducible ρ
      (AlgebraicClosure K) hρ
  exact cmHarrisMatsushimaRealReduction_of_finite D C ρ hn hρ

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
