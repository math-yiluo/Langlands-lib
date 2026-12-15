import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction
import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientStableOrbital
import Langlands.Shimura.PEL.HarrisStableOrbitalEllipticLimit
import Langlands.Shimura.PEL.HarrisNonEllipticVanishing

/-! # Kottwitz's Lemma 3.1 for the Harris group

The module proves `HarrisPseudoCoefficientStableOrbitalStatement` by applying
`harrisPseudoCoefficientStableOrbitalReduction` to the regular case, the elliptic limit
and the non-elliptic vanishing. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open scoped TensorProduct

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

/-- Kottwitz's Lemma 3.1 for the Harris similitude group (Kottwitz 1992, p. 659). -/
theorem harrisPseudoCoefficientStableOrbital [FiniteDimensional L W] :
    HarrisPseudoCoefficientStableOrbitalStatement.{u,v,w,a,h} D C ρ :=
  harrisPseudoCoefficientStableOrbitalReduction D C ρ
    (harrisRegularPseudoCoefficientStableOrbital D C ρ)
    (harrisStableOrbitalEllipticLimit D C ρ)
    (harrisStableOrbitalNonEllipticVanishing D C)

end Langlands.Shimura.KottwitzReal
