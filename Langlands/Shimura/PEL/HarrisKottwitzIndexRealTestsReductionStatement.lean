import Langlands.Representation.Archimedean.DolbeaultInfinitesimalCharacterStatement
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneCoefficientStatement
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneCohomologyComparisonStatement
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneCompactCharacterStatement
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneModuleComparisonStatement
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneRegularOrbitalStatement
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneTestFunctionStatement
import Langlands.Representation.RealReductive.EulerPoincareOrbitalStatement
import Langlands.Representation.RealReductive.HermitianDualKTypeStatement
import Langlands.Representation.RealReductive.IndexFunctionStatement
import Langlands.Shimura.PEL.HarrisKottwitzIndexRealTests
import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction

/-! # Reduction of the Harris real tests to the norm-one group -/

open NumberField Langlands.Archimedean
open Langlands.RealReductive Langlands.RealReductive.Bridge

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

/-- Kottwitz's index and Euler–Poincaré tests follow from the corresponding
functions on the norm-one group, the central-character criterion for Dolbeault
cohomology, the elliptic limit and the Harris comparison statements. -/
def HarrisKottwitzIndexRealTestsReductionStatement
  {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W) : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  let S := harrisNormOneRealReductive D C
  EulerPoincareOrbitalStatement.{w,w,h,0} S →
  IndexFunctionStatement.{w,w,h,0} S →
  DolbeaultInfinitesimalCharacterStatement.{w,w,h,0,0} →
  HarrisStableOrbitalEllipticLimitStatement D C ρ →
  HarrisNormOneScopeStatement D C →
  HarrisNormOneHermitianGradingStatement D C →
  HarrisNormOnePairStatement D C →
  HarrisNormOneRepresentationStatement.{u,v,w,h} D C →
  HarrisNormOneCoefficientStatement D C ρ →
  HarrisNormOneModuleComparisonStatement.{u,v,w,a,h} D C ρ →
  HarrisNormOneCohomologyComparisonStatement.{u,v,w,a,h,0} D C ρ →
  HermitianDualKTypeStatement.{w,w,0} S →
  HarrisNormOneCompactCharacterStatement.{u,v,w,a,0} D C ρ →
  HarrisNormOneRegularOrbitalStatement D C →
  HarrisNormOneTestFunctionStatement D C ρ →
  HarrisKottwitzIndexRealTestsStatement.{u,v,w,a,h} D C ρ

end Langlands.Shimura.KottwitzReal
