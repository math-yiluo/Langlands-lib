import Langlands.Representation.Archimedean.DolbeaultInfinitesimalCharacter
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneCoefficientProof
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneCohomologyComparisonProof
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneCompactCharacterProof
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneHermitianGradingProof
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneModuleComparisonProof
import Langlands.Representation.RealReductive.Bridge.HarrisNormOnePairProof
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneRegularOrbitalProof
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneRepresentationProof
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneScopeProof
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneTestFunctionProof
import Langlands.Representation.RealReductive.EulerPoincareOrbitalProof
import Langlands.Representation.RealReductive.HermitianDualKTypeProof
import Langlands.Representation.RealReductive.IndexFunctionProof
import Langlands.Shimura.PEL.HarrisKottwitzIndexRealTestsReductionProof
import Langlands.Shimura.PEL.HarrisStableOrbitalEllipticLimit

/-! # Index and Euler–Poincaré tests on the Harris similitude group -/

open NumberField Langlands.Archimedean
open Langlands.RealReductive Langlands.RealReductive.Bridge

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

/-- The Harris real tests have the same stable orbital values and give the integer
index trace and the Euler–Poincaré trace divided by `n`, respectively. -/
theorem harrisKottwitzIndexRealTests
    {E : Type u} {F : Type v} {A : Type w}
    [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    [Algebra E F] [Algebra.IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
    {W : Type a} [AddCommGroup W] [Module L W]
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
    [FiniteDimensional L W] : HarrisKottwitzIndexRealTestsStatement.{u,v,w,a,h} D C ρ := by
  let : Module.Finite ℚ A := D.finite_rat
  let S := harrisNormOneRealReductive D C
  exact harrisKottwitzIndexRealTestsReduction.{u,v,w,a,h} D C ρ
    (eulerPoincareOrbital.{w,w,h,0} S)
    (indexFunction.{w,w,h,0} S)
    dolbeaultInfinitesimalCharacter.{w,w,h,0,0}
    (harrisStableOrbitalEllipticLimit D C ρ)
    (harrisNormOneScopeStatement D C)
    (harrisNormOneHermitianGrading D C)
    (harrisNormOnePair D C)
    (harrisNormOneRepresentation.{u,v,w,h} D C)
    (harrisNormOneCoefficient D C ρ)
    (harrisNormOneModuleComparison.{u,v,w,a,h} D C ρ)
    (harrisNormOneCohomologyComparison.{u,v,w,a,h,0} D C ρ)
    (hermitianDualKType.{w,w,0} S)
    (harrisNormOneCompactCharacter.{u,v,w,a,0} D C ρ)
    (harrisNormOneRegularOrbital D C)
    (harrisNormOneTestFunction D C ρ)

end Langlands.Shimura.KottwitzReal
