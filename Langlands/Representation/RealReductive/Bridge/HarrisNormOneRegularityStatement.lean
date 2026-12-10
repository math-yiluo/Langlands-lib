import Langlands.Representation.RealReductive.Bridge.HarrisNormOneScopeStatement
import Langlands.Representation.RealReductive.Regular
import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction

/-! # Regularity on the Harris norm-one realization -/

noncomputable section

open NumberField
open Langlands.Shimura Langlands.Shimura.KottwitzReal

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- Placewise regular semisimplicity implies regularity on the connected norm-one
realization. On this locus the two notions of ellipticity agree. -/
def HarrisNormOneRegularityStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  let R := harrisSimilitude D C
  let S := harrisNormOneRealReductive D C
  ConnectedSpace R.zeroGroup →
  ∀ g : R.zeroGroup, IsRegularSemisimple D C (g : D.rationalInvolution.Points ℝ) →
    S.IsRegular g ∧
      (S.IsEllipticRegular g ↔ IsElliptic D C (g : D.rationalInvolution.Points ℝ))

end Langlands.RealReductive.Bridge
