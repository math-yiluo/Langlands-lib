import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientStableOrbitalDirectReduction
import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientOrdinaryOrbitalProof
import Langlands.Shimura.PEL.HarrisRegularEllipticCentralizerVolume
import Langlands.Shimura.PEL.HarrisRegularEllipticCharacterSum

/-! # Kottwitz's Lemma 3.1 at regular semisimple points of the Harris group -/

open Algebra NumberField

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The stable orbital integrals of a signed pseudo-coefficient at regular semisimple
points satisfy Kottwitz's vanishing and elliptic trace formulas. -/
theorem harrisRegularPseudoCoefficientStableOrbital [FiniteDimensional L W] :
    HarrisRegularPseudoCoefficientStableOrbitalStatement.{u,v,w,a,h} D C ρ :=
  harrisRegularPseudoCoefficientStableOrbitalDirectReduction D C ρ
    (harrisRegularPseudoCoefficientOrdinaryOrbital D C)
    (harrisRegularEllipticCentralizerVolume D C)
    (harrisRegularEllipticCharacterSum D C ρ)

end Langlands.Shimura.KottwitzReal
