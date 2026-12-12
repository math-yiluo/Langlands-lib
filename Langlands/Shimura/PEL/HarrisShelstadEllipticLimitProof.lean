import Langlands.Representation.RealReductive.UnitaryCartan.StableOrbitalLimit
import Langlands.Shimura.PEL.HarrisShelstadUnitaryWeylNumerator

/-! # Shelstad's elliptic stable orbital limit for the Harris group -/

open Algebra NumberField Langlands.RealReductive
open scoped Classical

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- Shelstad's Lemma 2.9.3 with the Harris compact-form masses and Kottwitz sign. -/
theorem harrisShelstadEllipticLimit : HarrisShelstadEllipticLimitStatement D C :=
  harrisShelstadEllipticLimit_of_unitaryLimit D C
    (unitaryStableOrbitalLimit (E →+* ℝ) n (harrisSignature n C.distinguished))

end Langlands.Shimura.KottwitzReal
