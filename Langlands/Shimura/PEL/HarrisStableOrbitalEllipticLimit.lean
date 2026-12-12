import Langlands.Shimura.PEL.HarrisShelstadEllipticLimitProof
import Langlands.Shimura.PEL.HarrisShelstadEllipticLimitReduction

/-! # The elliptic limit in Kottwitz's Lemma 3.1 for the Harris group -/

open Algebra NumberField

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- Kottwitz's regular stable orbital values imply the elliptic value at every
elliptic semisimple point of the Harris group. -/
theorem harrisStableOrbitalEllipticLimit [FiniteDimensional L W] :
    HarrisStableOrbitalEllipticLimitStatement D C ρ :=
  harrisShelstadEllipticLimitReduction D C ρ (harrisShelstadEllipticLimit D C)

end Langlands.Shimura.KottwitzReal
